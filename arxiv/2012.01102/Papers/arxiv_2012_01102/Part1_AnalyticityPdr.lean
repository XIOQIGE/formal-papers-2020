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
# Section 8: Inner `p↓` Helpers and Zero-Measure Elimination Core

This module provides composition helpers on `Finset`-indexed subsets (`compose_subset_graph`,
`bigTens_split_subset_iso`, `insert_inactive_ssur_zeroMeasure`) and proves
`pdr_elim_left_zeroMeasure` for eliminating prime modules spanning a `p↓` conclusion.
-/

namespace Papers.arxiv_2012_01102

public section

/-! ### Composition helpers for `skeletonCompose` and `bigTensGraph` -/

private theorem cast_adj {G₁ G₂ : Graph} (h : G₁ = G₂) (hcard : Fin G₁.card = Fin G₂.card)
    (a b : Fin G₁.card) :
    G₂.toLabeledGraph.graph.Adj (cast hcard a) (cast hcard b) ↔
      G₁.toLabeledGraph.graph.Adj a b := by
  subst h; rfl

private theorem cast_label {G₁ G₂ : Graph} (h : G₁ = G₂) (hcard : Fin G₁.card = Fin G₂.card)
    (a : Fin G₁.card) :
    G₂.toLabeledGraph.label (cast hcard a) = G₁.toLabeledGraph.label a := by
  subst h; rfl

theorem compose_child_isModule {n : ℕ} (Q : SimpleGraph (Fin n))
    (F : Fin n → Graph) (k : Fin n) :
    let e := SimpleGraph.FinVertexLabeledGraph.composeIso Q F
    IsModule (skeletonCompose Q F) {v | (e v).1 = k} := by
  intro e z hz u v hu hv
  rw [← e.map_adj_iff, ← e.map_adj_iff]
  have hzu : (e z).1 ≠ (e u).1 := by rw [hu]; exact hz
  have hzv : (e z).1 ≠ (e v).1 := by rw [hv]; exact hz
  simp only [SimpleGraph.LabeledGraph.compose_adj, hzu, hzv, IsEmpty.exists_iff, false_or, ne_eq,
    not_false_eq_true, true_and]
  rw [hu, hv]

/-- Lifts a prime module of a child graph `F k₀` to a prime module of `skeletonCompose Q F`. -/
noncomputable def primeModuleComposeChild {n : ℕ} (Q : SimpleGraph (Fin n))
    (F : Fin n → Graph) (k₀ : Fin n) {M : ℕ} {P : SimpleGraph (Fin M)}
    (pm : PrimeModule (F k₀) M P) : PrimeModule (skeletonCompose Q F) M P := by
  let e := SimpleGraph.FinVertexLabeledGraph.composeIso Q F
  exact
    { hn := pm.hn, hP := pm.hP
      fiber := fun i ↦ {v | ∃ u ∈ pm.fiber i, e v = ⟨k₀, u⟩}
      nonempty := fun i ↦ by
        obtain ⟨u, hu⟩ := pm.nonempty i
        exact ⟨e.symm ⟨k₀, u⟩, u, hu, e.apply_symm_apply _⟩
      disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun v ⟨u₁, hu₁, hv₁⟩ ⟨u₂, hu₂, hv₂⟩ ↦ by
        rw [hv₁] at hv₂; cases Sigma.mk.inj_iff.mp hv₂ |>.2
        exact (pm.disjoint i j hij).le_bot ⟨hu₁, hu₂⟩
      cross_adj := fun i j hij u ⟨xu, hxu, hu⟩ v ⟨xv, hxv, hv⟩ ↦ by
        rw [← e.map_adj_iff, hu, hv]
        simp only [SimpleGraph.LabeledGraph.compose_adj, exists_prop, true_and, ne_eq,
          not_true_eq_false, false_and, or_false]
        exact pm.cross_adj i j hij xu hxu xv hxv
      isModule := fun {z} hz {u v} hu hv ↦ by
        rcases Set.mem_iUnion.mp hu with ⟨ku, xu, hxu, hzu⟩
        rcases Set.mem_iUnion.mp hv with ⟨kv, xv, hxv, hzv⟩
        rw [← e.map_adj_iff, ← e.map_adj_iff, hzu, hzv]
        rcases hz' : e z with ⟨kz, xz⟩
        by_cases hkz : kz = k₀
        · subst hkz
          simp only [SimpleGraph.LabeledGraph.compose_adj, exists_prop, true_and, ne_eq,
            not_true_eq_false, false_and, or_false]
          have hxz : xz ∉ pm.support := fun hm ↦ by
            rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
            exact hz (Set.mem_iUnion.mpr ⟨k, xz, hk, hz'⟩)
          exact pm.isModule hxz (Set.mem_iUnion.mpr ⟨ku, hxu⟩) (Set.mem_iUnion.mpr ⟨kv, hxv⟩)
        · simp only [SimpleGraph.LabeledGraph.compose_adj, hkz, IsEmpty.exists_iff, false_or,
            ne_eq, not_false_eq_true, true_and] }

/-- Pulls cross-edge deletion of a lifted child prime module into `F k₀` in `skeletonCompose`. -/
noncomputable def delEdges_composeChild_iso {n : ℕ} (Q : SimpleGraph (Fin n))
    (F : Fin n → Graph) (k₀ : Fin n) {M : ℕ} {P : SimpleGraph (Fin M)}
    (pm : PrimeModule (F k₀) M P) (i₀ : Fin M) :
    GraphIso
      (delEdgesBetween (skeletonCompose Q F) ((primeModuleComposeChild Q F k₀ pm).fiber i₀)
        ((primeModuleComposeChild Q F k₀ pm).support \
          (primeModuleComposeChild Q F k₀ pm).fiber i₀))
      (skeletonCompose Q
        (Function.update F k₀ (delEdgesBetween (F k₀) (pm.fiber i₀) (pm.support \ pm.fiber i₀))))
          := by
  let pmC := primeModuleComposeChild Q F k₀ pm
  let F' := Function.update F k₀ (delEdgesBetween (F k₀) (pm.fiber i₀) (pm.support \ pm.fiber i₀))
  let e1 := SimpleGraph.FinVertexLabeledGraph.composeIso Q F
  let e2 := SimpleGraph.FinVertexLabeledGraph.composeIso Q F'
  let hcard : ∀ i : Fin n, (F i).card = (F' i).card := fun i ↦ by
    by_cases h : i = k₀
    · subst h; simp [F', delEdgesBetween_card]
    · simp [F', h]
  let eqSig : (i : Fin n) × Fin (F i).card ≃ (i : Fin n) × Fin (F' i).card :=
    Equiv.sigmaCongrRight fun i ↦ finCongr (hcard i)
  have hAdjCong : ∀ (G₁ G₂ : Graph) (h : G₁ = G₂) (hc : G₁.card = G₂.card)
      (a b : Fin G₁.card),
      G₂.toLabeledGraph.graph.Adj (finCongr hc a) (finCongr hc b) ↔
        G₁.toLabeledGraph.graph.Adj a b :=
    fun _ _ h _ _ _ ↦ by subst h; rfl
  have hLblCong : ∀ (G₁ G₂ : Graph) (h : G₁ = G₂) (hc : G₁.card = G₂.card) (a : Fin G₁.card),
      G₂.toLabeledGraph.label (finCongr hc a) = G₁.toLabeledGraph.label a :=
    fun _ _ h _ _ ↦ by subst h; rfl
  refine SimpleGraph.LabeledGraph.Iso.ofEquiv (e1.toEquiv.trans (eqSig.trans e2.toEquiv.symm)) ?_ ?_
  · intro u₀ v₀
    suffices ∀ u v : Fin (skeletonCompose Q F).card,
        (skeletonCompose Q F').graph.Adj (e2.symm (eqSig (e1 u))) (e2.symm (eqSig (e1 v))) ↔
        (skeletonCompose Q F).graph.Adj u v ∧
          ¬ ((u ∈ pmC.fiber i₀ ∧ v ∈ pmC.support \ pmC.fiber i₀) ∨
            (u ∈ pmC.support \ pmC.fiber i₀ ∧ v ∈ pmC.fiber i₀)) from this u₀ v₀
    intro u v
    rw [← e2.map_adj_iff, e2.apply_symm_apply, e2.apply_symm_apply, ← e1.map_adj_iff]
    have hmem_k0 : ∀ w xu, e1 w = ⟨k₀, xu⟩ → (w ∈ pmC.fiber i₀ ↔ xu ∈ pm.fiber i₀) ∧
        (w ∈ pmC.support \ pmC.fiber i₀ ↔ xu ∈ pm.support \ pm.fiber i₀) := fun w xu hw ↦ by
      have hf : w ∈ pmC.fiber i₀ ↔ xu ∈ pm.fiber i₀ :=
        ⟨(fun hm ↦ by
            rcases hm with ⟨x', hx', he⟩; rw [hw] at he
            cases eq_of_heq (Sigma.mk.inj_iff.mp he).2; exact hx'),
          fun hx ↦ ⟨xu, hx, hw⟩⟩
      have hs : w ∈ pmC.support ↔ xu ∈ pm.support :=
        ⟨(fun hm ↦ by
            rcases Set.mem_iUnion.mp hm with ⟨k, x', hx', he⟩; rw [hw] at he
            cases eq_of_heq (Sigma.mk.inj_iff.mp he).2; exact Set.mem_iUnion.mpr ⟨k, hx'⟩),
          (fun hx ↦ by
            rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩
            exact Set.mem_iUnion.mpr ⟨k, xu, hk, hw⟩)⟩
      exact ⟨hf, by simp only [Set.mem_sdiff, hs, hf]⟩
    have hnot_k0 : ∀ w k x, k ≠ k₀ → e1 w = ⟨k, x⟩ →
        w ∉ pmC.fiber i₀ ∧ w ∉ pmC.support \ pmC.fiber i₀ := fun w k x hk hw ↦
      ⟨(fun hm ↦ by rcases hm with ⟨_, _, he⟩; rw [hw] at he; exact hk (Sigma.mk.inj_iff.mp he).1),
        (fun ⟨hm, _⟩ ↦ by
          rcases Set.mem_iUnion.mp hm with ⟨_, _, _, he⟩
          rw [hw] at he; exact hk (Sigma.mk.inj_iff.mp he).1)⟩
    rcases hu : e1 u with ⟨ku, xu⟩; rcases hv : e1 v with ⟨kv, xv⟩
    simp only [eqSig, Equiv.sigmaCongrRight_apply, SimpleGraph.LabeledGraph.compose_adj]
    by_cases hukv : ku = kv
    · subst hukv
      by_cases hk : ku = k₀
      · subst hk
        obtain ⟨huf, hur⟩ := hmem_k0 u xu hu; obtain ⟨hvf, hvr⟩ := hmem_k0 v xv hv
        simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
        have hF' := hAdjCong (delEdgesBetween (F ku) (pm.fiber i₀) (pm.support \ pm.fiber i₀))
          (F' ku) (Function.update_self ku _ F).symm (hcard ku) xu xv
        exact hF'.trans ((delEdgesBetween_adj _ _ _ xu xv).trans (by rw [huf, hur, hvf, hvr]))
      · obtain ⟨huf, hur⟩ := hnot_k0 u ku xu hk hu
        simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
        have hF' := hAdjCong (F ku) (F' ku) (Function.update_of_ne hk _ F).symm (hcard ku) xu xv
        rw [hF']; tauto
    · simp only [hukv, IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and]
      by_cases hu0 : ku = k₀
      · subst hu0
        obtain ⟨hvf, hvr⟩ := hnot_k0 v kv xv (Ne.symm hukv) hv; tauto
      · obtain ⟨huf, hur⟩ := hnot_k0 u ku xu hu0 hu; tauto
  · intro u₀
    suffices ∀ u : Fin (skeletonCompose Q F).card,
        (skeletonCompose Q F').toLabeledGraph.label (e2.symm (eqSig (e1 u))) =
        (skeletonCompose Q F).toLabeledGraph.label u from this u₀
    intro u
    rw [← e2.map_label, e2.apply_symm_apply, ← e1.map_label]
    rcases e1 u with ⟨k, x⟩
    change (F' k).toLabeledGraph.label (finCongr (hcard k) x) = (F k).toLabeledGraph.label x
    by_cases hk : k = k₀
    · subst hk
      exact hLblCong (delEdgesBetween (F k) (pm.fiber i₀) (pm.support \ pm.fiber i₀)) (F' k)
        (Function.update_self k _ F).symm (hcard k) x
    · exact hLblCong (F k) (F' k) (Function.update_of_ne hk _ F).symm (hcard k) x

/-- Induced sub-skeleton of `Q` restricted to a vertex subset `S : Finset (Fin n)`. -/
noncomputable def compose_subset_graph {n : ℕ} (Q : SimpleGraph (Fin n))
    (S : Finset (Fin n)) : SimpleGraph (Fin S.card) :=
  Q.comap (fun a : Fin S.card ↦ (S.equivFin.symm a).1)

@[simp]
theorem compose_subset_graph_adj {n : ℕ} (Q : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (a b : Fin S.card) :
    (compose_subset_graph Q S).Adj a b ↔ Q.Adj (S.equivFin.symm a).1 (S.equivFin.symm b).1 :=
  Iff.rfl

/-- Splits `bigTensGraph F` into the tensor of the `S`-indexed and `Sᶜ`-indexed subfamilies. -/
noncomputable def bigTens_split_subset_iso {n : ℕ} (F : Fin n → Graph)
    (S : Finset (Fin n)) :
    GraphIso (bigTensGraph F)
      (tensGraph
        (bigTensGraph (fun a : Fin S.card ↦ F (S.equivFin.symm a).1))
        (bigTensGraph (fun b : Fin Sᶜ.card ↦ F (Sᶜ.equivFin.symm b).1))) := by
  let eS := S.equivFin
  let eSc := Sᶜ.equivFin
  let L := SimpleGraph.FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin S.card))
    (fun a : Fin S.card ↦ F (eS.symm a).1)
  let R := SimpleGraph.FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin Sᶜ.card))
    (fun b : Fin Sᶜ.card ↦ F (eSc.symm b).1)
  let eAll := SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin n)) F
  let eT := SimpleGraph.FinVertexLabeledGraph.tensIso L R
  let eL := SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin S.card))
    (fun a : Fin S.card ↦ F (eS.symm a).1)
  let eR := SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin Sᶜ.card))
    (fun b : Fin Sᶜ.card ↦ F (eSc.symm b).1)
  let toF : ((k : Fin n) × Fin (F k).card) →
      ((a : Fin S.card) × Fin (F (eS.symm a).1).card) ⊕
      ((b : Fin Sᶜ.card) × Fin (F (eSc.symm b).1).card) := fun ⟨k, x⟩ ↦
    if hk : k ∈ S then
      .inl ⟨eS ⟨k, hk⟩, cast (by rw [eS.symm_apply_apply]) x⟩
    else
      .inr ⟨eSc ⟨k, Finset.mem_compl.mpr hk⟩, cast (by rw [eSc.symm_apply_apply]) x⟩
  let invF : (((a : Fin S.card) × Fin (F (eS.symm a).1).card) ⊕
      ((b : Fin Sᶜ.card) × Fin (F (eSc.symm b).1).card)) →
      ((k : Fin n) × Fin (F k).card) := fun s ↦ match s with
    | .inl ⟨a, x⟩ => ⟨(eS.symm a).1, x⟩
    | .inr ⟨b, x⟩ => ⟨(eSc.symm b).1, x⟩
  let mid : ((k : Fin n) × Fin (F k).card) ≃
      ((a : Fin S.card) × Fin (F (eS.symm a).1).card) ⊕
      ((b : Fin Sᶜ.card) × Fin (F (eSc.symm b).1).card) :=
    { toFun := toF, invFun := invF
      left_inv := fun ⟨k, x⟩ ↦ by
        dsimp only [toF, invF]; by_cases hk : k ∈ S
        · simp only [hk, ↓reduceDIte]
          apply Sigma.ext
          · simp [eS.symm_apply_apply]
          · exact cast_heq _ _
        · simp only [hk, ↓reduceDIte]
          apply Sigma.ext
          · simp [eSc.symm_apply_apply]
          · exact cast_heq _ _
      right_inv := fun s ↦ by
        rcases s with ⟨a, x⟩ | ⟨b, x⟩
        · dsimp only [toF, invF]
          have ha : (eS.symm a).1 ∈ S := (eS.symm a).2
          simp only [ha, ↓reduceDIte]; congr 1
          apply Sigma.ext
          · dsimp only; simp [eS.apply_symm_apply]
          · exact cast_heq _ _
        · dsimp only [toF, invF]
          have hb : (eSc.symm b).1 ∉ S := Finset.mem_compl.mp (eSc.symm b).2
          simp only [hb, ↓reduceDIte]; congr 1
          apply Sigma.ext
          · dsimp only; simp [eSc.apply_symm_apply]
          · exact cast_heq _ _ }
  let eqv := eAll.toEquiv.trans
    (mid.trans ((Equiv.sumCongr eL.toEquiv.symm eR.toEquiv.symm).trans eT.toEquiv.symm))
  have hback : ∀ w : Fin (SimpleGraph.FinVertexLabeledGraph.tens L R).card,
      eAll (eqv.symm w) = match eT w with
        | .inl l => ⟨(eS.symm (eL l).1).1, (eL l).2⟩
        | .inr r => ⟨(eSc.symm (eR r).1).1, (eR r).2⟩ := fun w ↦ by
    change eAll (eAll.symm (mid.symm (Sum.map eL eR (eT w)))) = _
    rw [eAll.apply_symm_apply]; cases eT w <;> rfl
  refine SimpleGraph.LabeledGraph.Iso.symm (SimpleGraph.LabeledGraph.Iso.ofEquiv eqv.symm ?_ ?_)
  · intro u₀ v₀
    suffices ∀ u v : Fin (SimpleGraph.FinVertexLabeledGraph.tens L R).card,
        (SimpleGraph.FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin n)) F).graph.Adj
          (eqv.symm u) (eqv.symm v) ↔
        (SimpleGraph.FinVertexLabeledGraph.tens L R).graph.Adj u v from this u₀ v₀
    intro u v
    rw [← eAll.map_adj_iff, hback u, hback v, ← eT.map_adj_iff]
    cases eT u with
    | inl lu =>
      cases eT v with
      | inl lv =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.tens_adj_inl, ← eL.map_adj_iff]
        rcases eL lu with ⟨au, xu⟩; rcases eL lv with ⟨av, xv⟩
        simp only [SimpleGraph.LabeledGraph.compose_adj, SimpleGraph.top_adj]
        have hinj : (eS.symm au).1 = (eS.symm av).1 ↔ au = av :=
          ⟨fun h ↦ eS.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
        by_cases h : au = av
        · subst h; simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
        · have h' : (eS.symm au).1 ≠ (eS.symm av).1 := fun heq ↦ h (hinj.mp heq)
          simp only [h, h', IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, and_self]
      | inr rv =>
        dsimp only
        have hne : (eS.symm (eL lu).1).1 ≠ (eSc.symm (eR rv).1).1 := fun h ↦
          Finset.mem_compl.mp (eSc.symm (eR rv).1).2 (h ▸ (eS.symm (eL lu).1).2)
        refine iff_of_true ?_ (SimpleGraph.LabeledGraph.tens_adj_inl_inr _ _ _ _)
        simp only [SimpleGraph.LabeledGraph.compose_adj, hne, IsEmpty.exists_iff, false_or, ne_eq,
          not_false_eq_true, SimpleGraph.top_adj, and_self]
    | inr ru =>
      cases eT v with
      | inl lv =>
        dsimp only
        have hne : (eSc.symm (eR ru).1).1 ≠ (eS.symm (eL lv).1).1 := fun h ↦
          Finset.mem_compl.mp (eSc.symm (eR ru).1).2 (h.symm ▸ (eS.symm (eL lv).1).2)
        refine iff_of_true ?_ (SimpleGraph.LabeledGraph.tens_adj_inr_inl _ _ _ _)
        simp only [SimpleGraph.LabeledGraph.compose_adj, hne, IsEmpty.exists_iff, false_or, ne_eq,
          not_false_eq_true, SimpleGraph.top_adj, and_self]
      | inr rv =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.tens_adj_inr, ← eR.map_adj_iff]
        rcases eR ru with ⟨bu, xu⟩; rcases eR rv with ⟨bv, xv⟩
        simp only [SimpleGraph.LabeledGraph.compose_adj, SimpleGraph.top_adj]
        have hinj : (eSc.symm bu).1 = (eSc.symm bv).1 ↔ bu = bv :=
          ⟨fun h ↦ eSc.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
        by_cases h : bu = bv
        · subst h; simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
        · have h' : (eSc.symm bu).1 ≠ (eSc.symm bv).1 := fun heq ↦ h (hinj.mp heq)
          simp only [h, h', IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, and_self]
  · intro u₀
    suffices ∀ u : Fin (SimpleGraph.FinVertexLabeledGraph.tens L R).card,
        (SimpleGraph.FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin n))
          F).toLabeledGraph.label (eqv.symm u) =
        (SimpleGraph.FinVertexLabeledGraph.tens L R).toLabeledGraph.label u from this u₀
    intro u
    rw [← eAll.map_label, hback u, ← eT.map_label]
    cases eT u with
    | inl l => rw [SimpleGraph.LabeledGraph.tens_label_inl, ← eL.map_label]; rfl
    | inr r => rw [SimpleGraph.LabeledGraph.tens_label_inr, ← eR.map_label]; rfl

private noncomputable def bigTens_reindex_iso {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Graph) (F₂ : Fin m₂ → Graph) (σ : Fin m₁ ≃ Fin m₂)
    (hF : ∀ i, F₁ i = F₂ (σ i)) :
    GraphIso (bigTensGraph F₁) (bigTensGraph F₂) := by
  let e1 := SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin m₁)) F₁
  let e2 := SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin m₂)) F₂
  let eqSig : ((i : Fin m₁) × Fin (F₁ i).card) ≃ ((j : Fin m₂) × Fin (F₂ j).card) :=
    Equiv.sigmaCongr σ (fun i ↦ finCongr (congrArg SimpleGraph.FinVertexLabeledGraph.card (hF i)))
  have hEqSig : ∀ i x, eqSig ⟨i, x⟩ =
      ⟨σ i, finCongr (congrArg SimpleGraph.FinVertexLabeledGraph.card (hF i)) x⟩ := fun _ _ ↦ rfl
  have hAdjCong : ∀ (G₁ G₂ : Graph) (h : G₁ = G₂) (hc : G₁.card = G₂.card)
      (a b : Fin G₁.card),
      G₂.toLabeledGraph.graph.Adj (finCongr hc a) (finCongr hc b) ↔
        G₁.toLabeledGraph.graph.Adj a b :=
    fun _ _ h _ _ _ ↦ by subst h; rfl
  have hLblCong : ∀ (G₁ G₂ : Graph) (h : G₁ = G₂) (hc : G₁.card = G₂.card) (a : Fin G₁.card),
      G₂.toLabeledGraph.label (finCongr hc a) = G₁.toLabeledGraph.label a :=
    fun _ _ h _ _ ↦ by subst h; rfl
  refine SimpleGraph.LabeledGraph.Iso.ofEquiv (e1.toEquiv.trans (eqSig.trans e2.toEquiv.symm)) ?_ ?_
  · intro u₀ v₀
    suffices ∀ u v : Fin (SimpleGraph.FinVertexLabeledGraph.compose
        (⊤ : SimpleGraph (Fin m₁)) F₁).card,
        (SimpleGraph.FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin m₂)) F₂).graph.Adj
          (e2.symm (eqSig (e1 u))) (e2.symm (eqSig (e1 v))) ↔
        (SimpleGraph.FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin m₁)) F₁).graph.Adj u v
      from this u₀ v₀
    intro u v
    rw [← e2.map_adj_iff, e2.apply_symm_apply, e2.apply_symm_apply, ← e1.map_adj_iff]
    rcases e1 u with ⟨i₁, x₁⟩; rcases e1 v with ⟨i₂, x₂⟩
    rw [hEqSig, hEqSig]
    simp only [SimpleGraph.LabeledGraph.compose_adj, SimpleGraph.top_adj]
    by_cases h : i₁ = i₂
    · subst h
      simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      exact hAdjCong (F₁ i₁) (F₂ (σ i₁)) (hF i₁) _ x₁ x₂
    · have h' : σ i₁ ≠ σ i₂ := fun he ↦ h (σ.injective he)
      simp only [h, h', IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, and_self]
  · intro u₀
    suffices ∀ u : Fin (SimpleGraph.FinVertexLabeledGraph.compose
        (⊤ : SimpleGraph (Fin m₁)) F₁).card,
        (SimpleGraph.FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin m₂))
          F₂).toLabeledGraph.label (e2.symm (eqSig (e1 u))) =
        (SimpleGraph.FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin m₁))
          F₁).toLabeledGraph.label u
      from this u₀
    intro u
    rw [← e2.map_label, e2.apply_symm_apply, ← e1.map_label]
    rcases e1 u with ⟨i, x⟩
    exact hLblCong (F₁ i) (F₂ (σ i)) (hF i) _ x

private noncomputable def bigTens_singleton_iso {m : ℕ} (F : Fin m → Graph)
    (a₀ : Fin m) (huniq : ∀ a, a = a₀) :
    GraphIso (bigTensGraph F) (F a₀) := by
  let eB := SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin m)) F
  let eqv : ((a : Fin m) × Fin (F a).card) ≃ Fin (F a₀).card :=
    { toFun := fun ⟨a, x⟩ ↦ finCongr (congrArg (fun k ↦ (F k).card) (huniq a)) x
      invFun := fun x ↦ ⟨a₀, x⟩
      left_inv := fun ⟨a, x⟩ ↦ by
        have h : a = a₀ := huniq a
        subst h; rfl
      right_inv := fun _ ↦ rfl }
  have hEqv : ∀ x : Fin (F a₀).card, eqv ⟨a₀, x⟩ = x := fun _ ↦ rfl
  refine SimpleGraph.LabeledGraph.Iso.ofEquiv (eB.toEquiv.trans eqv) ?_ ?_
  · intro u₀ v₀
    suffices ∀ u v : Fin (SimpleGraph.FinVertexLabeledGraph.compose
        (⊤ : SimpleGraph (Fin m)) F).card,
        (F a₀).graph.Adj (eqv (eB u)) (eqv (eB v)) ↔
        (SimpleGraph.FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin m)) F).graph.Adj u v
      from this u₀ v₀
    intro u v
    rw [← eB.map_adj_iff]
    rcases eB u with ⟨au, xu⟩; rcases eB v with ⟨av, xv⟩
    have h1 : au = a₀ := huniq au; have h2 : av = a₀ := huniq av
    subst h1; subst h2
    rw [hEqv, hEqv]
    simp only [SimpleGraph.LabeledGraph.compose_adj, exists_prop, true_and, ne_eq,
      not_true_eq_false, false_and, or_false]
  · intro u₀
    suffices ∀ u : Fin (SimpleGraph.FinVertexLabeledGraph.compose
        (⊤ : SimpleGraph (Fin m)) F).card,
        (F a₀).toLabeledGraph.label (eqv (eB u)) =
        (SimpleGraph.FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin m))
          F).toLabeledGraph.label u
      from this u₀
    intro u
    rw [← eB.map_label]
    rcases eB u with ⟨au, xu⟩
    have h1 : au = a₀ := huniq au; subst h1
    rfl

private noncomputable def bigTens_split_erase_iso {n : ℕ} (M₁ : Fin n → Graph)
    (T : Finset (Fin n)) (k₀ : Fin n) (hk₀ : k₀ ∈ Tᶜ) :
    let T' : Finset (Fin n) := insert k₀ T
    GraphIso
      (bigTensGraph (fun j : Fin Tᶜ.card ↦ M₁ (Tᶜ.equivFin.symm j).1))
      (tensGraph
        (bigTensGraph (fun j : Fin T'ᶜ.card ↦ M₁ (T'ᶜ.equivFin.symm j).1))
        (M₁ k₀)) := by
  intro T'
  let F : Fin Tᶜ.card → Graph := fun j ↦ M₁ (Tᶜ.equivFin.symm j).1
  let j₀ : Fin Tᶜ.card := Tᶜ.equivFin ⟨k₀, hk₀⟩
  let S : Finset (Fin Tᶜ.card) := {j₀}ᶜ
  have hT'c : T'ᶜ = Tᶜ.erase k₀ := by
    ext x; simp [T', Finset.mem_compl, Finset.mem_erase]
  have hmem_Tc : ∀ j' : Fin T'ᶜ.card, (T'ᶜ.equivFin.symm j').1 ∈ Tᶜ := fun j' ↦ by
    have h := Finset.mem_compl.mp (T'ᶜ.equivFin.symm j').2
    exact Finset.mem_compl.mpr fun ht ↦ h (Finset.mem_insert_of_mem ht)
  have hmem_ne : ∀ j' : Fin T'ᶜ.card, (T'ᶜ.equivFin.symm j').1 ≠ k₀ := fun j' ↦ by
    have h := Finset.mem_compl.mp (T'ᶜ.equivFin.symm j').2
    exact fun heq ↦ h (heq ▸ Finset.mem_insert_self k₀ T)
  have hmem_T'c : ∀ a : Fin S.card, (Tᶜ.equivFin.symm (S.equivFin.symm a).1).1 ∈ T'ᶜ := fun a ↦ by
    rw [hT'c, Finset.mem_erase]
    refine ⟨fun heq ↦ ?_, (Tᶜ.equivFin.symm _).2⟩
    have h1 : (S.equivFin.symm a).1 = j₀ :=
      Tᶜ.equivFin.symm.injective (Subtype.ext (heq.trans (by simp [j₀])))
    exact Finset.mem_compl.mp (S.equivFin.symm a).2 (Finset.mem_singleton.mpr h1)
  have hmem_S : ∀ j' : Fin T'ᶜ.card,
      Tᶜ.equivFin ⟨(T'ᶜ.equivFin.symm j').1, hmem_Tc j'⟩ ∈ S := fun j' ↦ by
    rw [Finset.mem_compl, Finset.mem_singleton]
    intro heq
    have h1 := congrArg (fun x ↦ (Tᶜ.equivFin.symm x).1) heq
    simp only [j₀, Equiv.symm_apply_apply] at h1
    exact hmem_ne j' h1
  let σ : Fin S.card ≃ Fin T'ᶜ.card :=
    { toFun := fun a ↦ T'ᶜ.equivFin ⟨(Tᶜ.equivFin.symm (S.equivFin.symm a).1).1, hmem_T'c a⟩
      invFun := fun j' ↦ S.equivFin
        ⟨Tᶜ.equivFin ⟨(T'ᶜ.equivFin.symm j').1, hmem_Tc j'⟩, hmem_S j'⟩
      left_inv := fun a ↦ by
        apply S.equivFin.symm.injective; apply Subtype.ext
        apply Tᶜ.equivFin.symm.injective; apply Subtype.ext
        simp only [Equiv.symm_apply_apply]
      right_inv := fun j' ↦ by
        apply T'ᶜ.equivFin.symm.injective; apply Subtype.ext
        simp only [Equiv.symm_apply_apply] }
  have hσ : ∀ a, σ a =
      T'ᶜ.equivFin ⟨(Tᶜ.equivFin.symm (S.equivFin.symm a).1).1, hmem_T'c a⟩ := fun _ ↦ rfl
  have hL : GraphIso (bigTensGraph (fun a : Fin S.card ↦ F (S.equivFin.symm a).1))
      (bigTensGraph (fun j : Fin T'ᶜ.card ↦ M₁ (T'ᶜ.equivFin.symm j).1)) :=
    bigTens_reindex_iso _ _ σ (fun a ↦ by
      rw [hσ]; simp only [F, Equiv.symm_apply_apply])
  have hj₀_mem : j₀ ∈ Sᶜ := by simp [S]
  let b₀ : Fin Sᶜ.card := Sᶜ.equivFin ⟨j₀, hj₀_mem⟩
  have hb_uniq : ∀ b : Fin Sᶜ.card, b = b₀ := fun b ↦ by
    apply Sᶜ.equivFin.symm.injective; apply Subtype.ext
    have hb : (Sᶜ.equivFin.symm b).1 ∈ ({j₀} : Finset (Fin Tᶜ.card)) := by
      simpa [S] using (Sᶜ.equivFin.symm b).2
    simpa [b₀] using Finset.mem_singleton.mp hb
  have hR : GraphIso (bigTensGraph (fun b : Fin Sᶜ.card ↦ F (Sᶜ.equivFin.symm b).1)) (M₁ k₀) :=
    (bigTens_singleton_iso _ b₀ hb_uniq).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by
        dsimp only [F, b₀, j₀]; simp only [Equiv.symm_apply_apply]))
  exact (bigTens_split_subset_iso F S).trans
    (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr hL hR)

private noncomputable def plug_insert_subset_iso {n : ℕ} (Q : SimpleGraph (Fin n))
    (M₁ : Fin n → Graph) (Y_N : Graph) (T : Finset (Fin n)) (k₀ : Fin n) (hk₀n : k₀ ∉ T) :
    let T' : Finset (Fin n) := insert k₀ T
    let eT := T.equivFin
    let MT := skeletonCompose (compose_subset_graph Qᶜ T) (fun a : Fin T.card ↦ M₁ (eT.symm a).1)
    let MT' := skeletonCompose (compose_subset_graph Qᶜ T')
      (fun a : Fin T'.card ↦ M₁ (T'.equivFin.symm a).1)
    let eMT := SimpleGraph.FinVertexLabeledGraph.composeIso (compose_subset_graph Qᶜ T)
      (fun a : Fin T.card ↦ M₁ (eT.symm a).1)
    let ePar := SimpleGraph.FinVertexLabeledGraph.parIso MT Y_N
    let S_k : Set (Fin (parGraph MT Y_N).card) :=
      {v | ∃ w, ePar v = .inl w ∧ Qᶜ.Adj k₀ (eT.symm (eMT w).1).1}
    GraphIso (contextPlug (parGraph MT Y_N) S_k (M₁ k₀)) (parGraph MT' Y_N) := by
  intro T' eT MT MT' eMT ePar S_k
  let eT' := T'.equivFin
  let eMT' := SimpleGraph.FinVertexLabeledGraph.composeIso (compose_subset_graph Qᶜ T')
    (fun a : Fin T'.card ↦ M₁ (eT'.symm a).1)
  let ePl := SimpleGraph.FinVertexLabeledGraph.plugIso (parGraph MT Y_N) S_k (M₁ k₀)
  let ePar' := SimpleGraph.FinVertexLabeledGraph.parIso MT' Y_N
  let toF : (((a : Fin T.card) × Fin (M₁ (eT.symm a).1).card) ⊕ Fin Y_N.card) ⊕
        Fin (M₁ k₀).card →
      ((a' : Fin T'.card) × Fin (M₁ (eT'.symm a').1).card) ⊕ Fin Y_N.card := fun s ↦
    match s with
    | .inl (.inl ⟨a, u⟩) =>
      .inl ⟨eT' ⟨(eT.symm a).1, Finset.mem_insert_of_mem (eT.symm a).2⟩,
        cast (by rw [eT'.symm_apply_apply]) u⟩
    | .inl (.inr y) => .inr y
    | .inr m => .inl ⟨eT' ⟨k₀, Finset.mem_insert_self k₀ T⟩,
        cast (by rw [eT'.symm_apply_apply]) m⟩
  let invF : (((a' : Fin T'.card) × Fin (M₁ (eT'.symm a').1).card) ⊕ Fin Y_N.card) →
      (((a : Fin T.card) × Fin (M₁ (eT.symm a).1).card) ⊕ Fin Y_N.card) ⊕
        Fin (M₁ k₀).card := fun t ↦
    match t with
    | .inr y => .inl (.inr y)
    | .inl ⟨a', u⟩ =>
      if h : (eT'.symm a').1 = k₀ then .inr (cast (by rw [h]) u)
      else
        have ha : (eT'.symm a').1 ∈ T :=
          (Finset.mem_insert.mp (eT'.symm a').2).resolve_left h
        .inl (.inl ⟨eT ⟨(eT'.symm a').1, ha⟩, cast (by rw [eT.symm_apply_apply]) u⟩)
  let mid : ((((a : Fin T.card) × Fin (M₁ (eT.symm a).1).card) ⊕ Fin Y_N.card) ⊕
        Fin (M₁ k₀).card) ≃
      (((a' : Fin T'.card) × Fin (M₁ (eT'.symm a').1).card) ⊕ Fin Y_N.card) :=
    { toFun := toF, invFun := invF
      left_inv := fun s ↦ by
        rcases s with (⟨a, u⟩ | y) | m
        · dsimp only [toF, invF]
          have hne : (eT'.symm (eT' ⟨(eT.symm a).1,
              Finset.mem_insert_of_mem (eT.symm a).2⟩)).1 ≠ k₀ := by
            rw [eT'.symm_apply_apply]; exact fun he ↦ hk₀n (he ▸ (eT.symm a).2)
          simp only [hne, ↓reduceDIte]
          congr 2; apply Sigma.ext
          · exact (eT.eq_symm_apply).mp (Subtype.ext (by simp [eT'.symm_apply_apply]))
          · exact (cast_heq _ _).trans (cast_heq _ _)
        · rfl
        · dsimp only [toF, invF]
          have heq : (eT'.symm (eT' ⟨k₀, Finset.mem_insert_self k₀ T⟩)).1 = k₀ := by
            simp [eT'.symm_apply_apply]
          simp only [heq, ↓reduceDIte]
          exact congrArg Sum.inr (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))
      right_inv := fun t ↦ by
        rcases t with ⟨a', u⟩ | y
        · dsimp only [toF, invF]; by_cases h : (eT'.symm a').1 = k₀
          · simp only [h, ↓reduceDIte]; congr 1; apply Sigma.ext
            · exact (eT'.eq_symm_apply).mp (Subtype.ext h.symm)
            · exact (cast_heq _ _).trans (cast_heq _ _)
          · simp only [h, ↓reduceDIte]; congr 1; apply Sigma.ext
            · exact (eT'.eq_symm_apply).mp (Subtype.ext (by simp [eT.symm_apply_apply]))
            · exact (cast_heq _ _).trans (cast_heq _ _)
        · rfl }
  let eqv := ePl.toEquiv.trans
    ((Equiv.sumCongr (ePar.toEquiv.trans (Equiv.sumCongr eMT.toEquiv (Equiv.refl _)))
      (Equiv.refl _)).trans
      (mid.trans ((Equiv.sumCongr eMT'.toEquiv.symm (Equiv.refl _)).trans ePar'.toEquiv.symm)))
  have hmap : ∀ u, ePar' (eqv u) = match ePl u with
      | .inl v => match ePar v with
        | .inl w => .inl (eMT'.symm ⟨eT' ⟨(eT.symm (eMT w).1).1,
            Finset.mem_insert_of_mem (eT.symm (eMT w).1).2⟩,
            cast (by rw [eT'.symm_apply_apply]) (eMT w).2⟩)
        | .inr y => .inr y
      | .inr m => .inl (eMT'.symm ⟨eT' ⟨k₀, Finset.mem_insert_self k₀ T⟩,
          cast (by rw [eT'.symm_apply_apply]) m⟩) := fun u ↦ by
    change ePar' (ePar'.symm
      (Sum.map eMT'.symm id (mid (Sum.map (Sum.map eMT id ∘ ePar) id (ePl u))))) = _
    rw [ePar'.apply_symm_apply]
    cases ePl u with
    | inl v => rw [Sum.map_inl]; dsimp only [Function.comp_apply]; cases ePar v <;> rfl
    | inr m => rfl
  refine SimpleGraph.LabeledGraph.Iso.ofEquiv eqv ?_ ?_
  · intro u v
    rw [← ePar'.map_adj_iff, hmap u, hmap v, ← ePl.map_adj_iff]
    cases hu : ePl u with
    | inl vu =>
      cases hv : ePl v with
      | inl vv =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl, ← ePar.map_adj_iff]
        cases hvu : ePar vu with
        | inl wu =>
          cases hvv : ePar vv with
          | inl wv =>
            dsimp only
            rw [SimpleGraph.LabeledGraph.par_adj_inl, SimpleGraph.LabeledGraph.par_adj_inl,
              ← eMT'.map_adj_iff, eMT'.apply_symm_apply, eMT'.apply_symm_apply,
              ← eMT.map_adj_iff]
            rcases eMT wu with ⟨au, xu⟩; rcases eMT wv with ⟨av, xv⟩
            simp only [SimpleGraph.LabeledGraph.compose_adj, compose_subset_graph_adj]
            have hinj : eT' ⟨(eT.symm au).1, Finset.mem_insert_of_mem (eT.symm au).2⟩ =
                eT' ⟨(eT.symm av).1, Finset.mem_insert_of_mem (eT.symm av).2⟩ ↔ au = av :=
              ⟨fun h ↦ eT.symm.injective (Subtype.ext (Subtype.mk.inj (eT'.injective h))),
                fun h ↦ by subst h; rfl⟩
            by_cases h : au = av
            · subst h
              simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
              exact cast_adj (congrArg M₁ (by simp [eT'.symm_apply_apply])) _ xu xv
            · have h' : eT' ⟨(eT.symm au).1, Finset.mem_insert_of_mem (eT.symm au).2⟩ ≠
                  eT' ⟨(eT.symm av).1, Finset.mem_insert_of_mem (eT.symm av).2⟩ :=
                fun he ↦ h (hinj.mp he)
              simp only [h, h', IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and]
              dsimp only [eT']
              simp only [Equiv.symm_apply_apply]
              rfl
          | inr yv =>
            dsimp only
            exact iff_of_false (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
              (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
        | inr yu =>
          cases hvv : ePar vv with
          | inl wv =>
            dsimp only
            exact iff_of_false (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
              (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
          | inr yv =>
            dsimp only
            rw [SimpleGraph.LabeledGraph.par_adj_inr, SimpleGraph.LabeledGraph.par_adj_inr]
      | inr mv =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
        cases hvu : ePar vu with
        | inl wu =>
          dsimp only
          rw [SimpleGraph.LabeledGraph.par_adj_inl, ← eMT'.map_adj_iff,
            eMT'.apply_symm_apply, eMT'.apply_symm_apply]
          have hne : eT' ⟨(eT.symm (eMT wu).1).1,
            Finset.mem_insert_of_mem (eT.symm (eMT wu).1).2⟩ ≠
              eT' ⟨k₀, Finset.mem_insert_self k₀ T⟩ := fun he ↦
            hk₀n ((Subtype.mk.inj (eT'.injective he)) ▸ (eT.symm (eMT wu).1).2)
          simp only [SimpleGraph.LabeledGraph.compose_adj, compose_subset_graph_adj, hne,
            IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and]
          dsimp only [eT']
          simp only [Equiv.symm_apply_apply]
          constructor
          · intro hadj; exact ⟨wu, hvu, hadj.symm⟩
          · rintro ⟨w', hw', hadj⟩
            rw [hvu] at hw'; cases Sum.inl.inj hw'; exact hadj.symm
        | inr yu =>
          dsimp only
          exact iff_of_false (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
            (fun ⟨_, hw, _⟩ ↦ by rw [hvu] at hw; cases hw)
    | inr mu =>
      cases hv : ePl v with
      | inl vv =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]
        cases hvv : ePar vv with
        | inl wv =>
          dsimp only
          rw [SimpleGraph.LabeledGraph.par_adj_inl, ← eMT'.map_adj_iff,
            eMT'.apply_symm_apply, eMT'.apply_symm_apply]
          have hne : eT' ⟨k₀, Finset.mem_insert_self k₀ T⟩ ≠
              eT' ⟨(eT.symm (eMT wv).1).1, Finset.mem_insert_of_mem (eT.symm (eMT wv).1).2⟩ :=
            fun he ↦ hk₀n ((Subtype.mk.inj (eT'.injective he)).symm ▸ (eT.symm (eMT wv).1).2)
          simp only [SimpleGraph.LabeledGraph.compose_adj, compose_subset_graph_adj, hne,
            IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and]
          dsimp only [eT']
          simp only [Equiv.symm_apply_apply]
          constructor
          · intro hadj; exact ⟨wv, hvv, hadj⟩
          · rintro ⟨w', hw', hadj⟩
            rw [hvv] at hw'; cases Sum.inl.inj hw'; exact hadj
        | inr yv =>
          dsimp only
          exact iff_of_false (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
            (fun ⟨_, hw, _⟩ ↦ by rw [hvv] at hw; cases hw)
      | inr mv =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.par_adj_inl,
          ← eMT'.map_adj_iff, eMT'.apply_symm_apply, eMT'.apply_symm_apply]
        simp only [SimpleGraph.LabeledGraph.compose_adj, exists_prop, true_and, ne_eq,
          not_true_eq_false, false_and, or_false]
        exact cast_adj (congrArg M₁ (by simp [eT'.symm_apply_apply])) _ mu mv
  · intro u
    rw [← ePar'.map_label, hmap u, ← ePl.map_label]
    cases hu : ePl u with
    | inl v =>
      dsimp only
      rw [SimpleGraph.LabeledGraph.plug_label_inl, ← ePar.map_label]
      cases hv : ePar v with
      | inl w =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.par_label_inl, SimpleGraph.LabeledGraph.par_label_inl,
          ← eMT'.map_label, eMT'.apply_symm_apply, ← eMT.map_label]
        rcases eMT w with ⟨a, x⟩
        exact cast_label (congrArg M₁ (by simp [eT'.symm_apply_apply])) _ x
      | inr y => dsimp only; rfl
    | inr m =>
      dsimp only
      rw [SimpleGraph.LabeledGraph.plug_label_inr, SimpleGraph.LabeledGraph.par_label_inl,
        ← eMT'.map_label, eMT'.apply_symm_apply]
      exact cast_label (congrArg M₁ (by simp [eT'.symm_apply_apply])) _ m

theorem insert_inactive_ssur_zeroMeasure (G : Graph) {n : ℕ} (Q : SimpleGraph (Fin n))
    (M₁ : Fin n → Graph) (Y_N : Graph) (hYN : 0 < Y_N.card) :
    ∀ (k : ℕ) (T : Finset (Fin n)), Tᶜ.card = k →
      (∀ i, i ∉ T → 0 < (M₁ i).card) →
      ∃ c : GSplusChain
        (tensGraph
          (bigTensGraph (fun j : Fin Tᶜ.card ↦ M₁ (Tᶜ.equivFin.symm j).1))
          (parGraph
            (skeletonCompose (compose_subset_graph Qᶜ T)
              (fun a : Fin T.card ↦ M₁ (T.equivFin.symm a).1))
            Y_N))
        (parGraph (skeletonCompose Qᶜ M₁) Y_N), c.measure G = 0 := by
  intro k
  induction k with
  | zero =>
    intro T hT0 _
    have hTuniv : T = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have hpos : 0 < Tᶜ.card := Finset.card_pos.mpr ⟨x, Finset.mem_compl.mpr hx⟩
      omega
    let eT := T.equivFin
    let eSub := SimpleGraph.FinVertexLabeledGraph.composeIso (compose_subset_graph Qᶜ T)
      (fun a : Fin T.card ↦ M₁ (eT.symm a).1)
    let eAll := SimpleGraph.FinVertexLabeledGraph.composeIso Qᶜ M₁
    have hTc0 : (bigTensGraph (fun j : Fin Tᶜ.card ↦ M₁ (Tᶜ.equivFin.symm j).1)).card = 0 := by
      change (SimpleGraph.FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin Tᶜ.card)) _).card = 0
      rw [SimpleGraph.FinVertexLabeledGraph.compose_card]
      exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (hT0 ▸ j)
    let mid : ((a : Fin T.card) × Fin (M₁ (eT.symm a).1).card) ≃
        ((i : Fin n) × Fin (M₁ i).card) :=
      { toFun := fun ⟨a, x⟩ ↦ ⟨(eT.symm a).1, x⟩
        invFun := fun ⟨i, x⟩ ↦
          ⟨eT ⟨i, hTuniv ▸ Finset.mem_univ i⟩, cast (by rw [eT.symm_apply_apply]) x⟩
        left_inv := fun ⟨a, x⟩ ↦ by
          apply Sigma.ext
          · dsimp only; simp [eT.apply_symm_apply]
          · exact cast_heq _ _
        right_inv := fun ⟨i, x⟩ ↦ by
          apply Sigma.ext
          · dsimp only; simp [eT.symm_apply_apply]
          · exact cast_heq _ _ }
    have eSubAll : GraphIso
        (skeletonCompose (compose_subset_graph Qᶜ T) (fun a : Fin T.card ↦ M₁ (eT.symm a).1))
        (skeletonCompose Qᶜ M₁) :=
      SimpleGraph.LabeledGraph.Iso.ofEquiv (eSub.toEquiv.trans (mid.trans eAll.toEquiv.symm))
        (fun {u₀ v₀} ↦ by
          suffices ∀ u v : Fin (SimpleGraph.FinVertexLabeledGraph.compose
              (compose_subset_graph Qᶜ T) (fun a : Fin T.card ↦ M₁ (eT.symm a).1)).card,
              (SimpleGraph.FinVertexLabeledGraph.compose Qᶜ M₁).graph.Adj
                (eAll.symm (mid (eSub u))) (eAll.symm (mid (eSub v))) ↔
              (SimpleGraph.FinVertexLabeledGraph.compose (compose_subset_graph Qᶜ T)
                (fun a : Fin T.card ↦ M₁ (eT.symm a).1)).graph.Adj u v from this u₀ v₀
          intro u v
          rw [← eAll.map_adj_iff, eAll.apply_symm_apply, eAll.apply_symm_apply, ← eSub.map_adj_iff]
          rcases eSub u with ⟨au, xu⟩; rcases eSub v with ⟨av, xv⟩
          simp only [mid, Equiv.coe_fn_mk, SimpleGraph.LabeledGraph.compose_adj,
            compose_subset_graph_adj]
          have hinj : (eT.symm au).1 = (eT.symm av).1 ↔ au = av :=
            ⟨fun h ↦ eT.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
          by_cases h : au = av
          · subst h
            simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
          · have h' : (eT.symm au).1 ≠ (eT.symm av).1 := fun heq ↦ h (hinj.mp heq)
            simp only [h, h', IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and]
            rfl)
        (fun u₀ ↦ by
          suffices ∀ u : Fin (SimpleGraph.FinVertexLabeledGraph.compose
              (compose_subset_graph Qᶜ T) (fun a : Fin T.card ↦ M₁ (eT.symm a).1)).card,
              (SimpleGraph.FinVertexLabeledGraph.compose Qᶜ M₁).toLabeledGraph.label
                (eAll.symm (mid (eSub u))) =
              (SimpleGraph.FinVertexLabeledGraph.compose (compose_subset_graph Qᶜ T)
                (fun a : Fin T.card ↦ M₁ (eT.symm a).1)).toLabeledGraph.label u from this u₀
          intro u
          rw [← eAll.map_label, eAll.apply_symm_apply, ← eSub.map_label]; rfl)
    let eFinal := (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr (isoEmptyOfCardZero hTc0)
      (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eSubAll
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl Y_N))).trans
      ((SimpleGraph.FinVertexLabeledGraph.Iso.tensComm).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.tensEmpty _))
    exact ⟨.iso eFinal, GSplusChain.measure_iso G eFinal⟩
  | succ k ih =>
    intro T hTcard hM
    have hne : Tᶜ.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨k₀, hk₀⟩ := hne
    have hk₀n : k₀ ∉ T := Finset.mem_compl.mp hk₀
    let T' : Finset (Fin n) := insert k₀ T
    have hT'c : T'ᶜ = Tᶜ.erase k₀ := by
      ext x; simp [T', Finset.mem_compl, Finset.mem_erase]
    have hT'card : T'ᶜ.card = k := by
      rw [hT'c, Finset.card_erase_of_mem hk₀]; omega
    obtain ⟨cRest, hcRest⟩ :=
      ih T' hT'card (fun i hi ↦ hM i (fun ht ↦ hi (Finset.mem_insert_of_mem ht)))
    let eT := T.equivFin
    let eT' := T'.equivFin
    let eTc := Tᶜ.equivFin
    let eT'c := T'ᶜ.equivFin
    let MT := skeletonCompose (compose_subset_graph Qᶜ T) (fun a : Fin T.card ↦ M₁ (eT.symm a).1)
    let MT' := skeletonCompose (compose_subset_graph Qᶜ T')
      (fun a : Fin T'.card ↦ M₁ (eT'.symm a).1)
    let BTc := bigTensGraph (fun j : Fin Tᶜ.card ↦ M₁ (eTc.symm j).1)
    let BT'c := bigTensGraph (fun j : Fin T'ᶜ.card ↦ M₁ (eT'c.symm j).1)
    let hBTc_split : GraphIso BTc (tensGraph BT'c (M₁ k₀)) :=
      bigTens_split_erase_iso M₁ T k₀ hk₀
    let eMT := SimpleGraph.FinVertexLabeledGraph.composeIso (compose_subset_graph Qᶜ T)
      (fun a : Fin T.card ↦ M₁ (eT.symm a).1)
    let ePar := SimpleGraph.FinVertexLabeledGraph.parIso MT Y_N
    let S_k : Set (Fin (parGraph MT Y_N).card) :=
      {v | ∃ w, ePar v = .inl w ∧ Qᶜ.Adj k₀ (eT.symm (eMT w).1).1}
    have hSk_ne : S_k ≠ Set.univ := fun heq ↦ by
      have hmem : ePar.symm (.inr ⟨0, hYN⟩) ∈ S_k := heq.symm ▸ Set.mem_univ _
      rcases hmem with ⟨_, hw, _⟩; rw [ePar.apply_symm_apply] at hw; cases hw
    let hPlug_iso : GraphIso (contextPlug (parGraph MT Y_N) S_k (M₁ k₀)) (parGraph MT' Y_N) :=
      plug_insert_subset_iso Q M₁ Y_N T k₀ hk₀n
    let eStep1 : GraphIso (tensGraph BTc (parGraph MT Y_N))
        (contextPlug BT'c Set.univ (tensGraph (parGraph MT Y_N) (M₁ k₀))) :=
      (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr hBTc_split
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)).trans
        ((SimpleGraph.FinVertexLabeledGraph.Iso.tensAssoc).trans
          ((SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl BT'c)
            (SimpleGraph.FinVertexLabeledGraph.Iso.tensComm)).trans
            (tensGraph_eq_plug_univ BT'c _)))
    let eStep2 : GraphIso (tensGraph BT'c (parGraph MT' Y_N))
        (contextPlug BT'c Set.univ (contextPlug (parGraph MT Y_N) S_k (M₁ k₀))) :=
      (tensGraph_eq_plug_univ BT'c _).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl BT'c) hPlug_iso.symm (fun _ ↦ Iff.rfl))
    let s1 : GSplusStep (tensGraph BTc (parGraph MT Y_N)) (tensGraph BT'c (parGraph MT' Y_N)) :=
      .ssurStep BT'c Set.univ (parGraph MT Y_N) S_k (M₁ k₀) hSk_ne (hM k₀ hk₀n) eStep1 eStep2
    exact ⟨(GSplusChain.single s1).append cRest, by
      rw [GSplusChain.measure_append, GSplusChain.measure_single, hcRest, add_zero]
      rfl⟩

theorem primeGraph_compl {n : ℕ} {Q : SimpleGraph (Fin n)} (hQ : Q.IsPrimeGraph) :
    Qᶜ.IsPrimeGraph := by
  intro U hU
  apply hQ
  intro z hz u v hu hv
  have hzu : z ≠ u := fun h ↦ hz (h ▸ hu)
  have hzv : z ≠ v := fun h ↦ hz (h ▸ hv)
  have h := hU hz hu hv
  simp only [SimpleGraph.compl_adj, hzu, hzv, ne_eq, not_false_eq_true, true_and] at h
  exact not_iff_not.mp h

/-- Pulls deletion of cross-edges of a left-supported prime module across `parGraph`. -/
noncomputable def par_delEdges_left_iso (A B : Graph) {M : ℕ} {P : SimpleGraph (Fin M)}
    (pm : PrimeModule (parGraph A B) M P) (pmA : PrimeModule A M P) (i₀ : Fin M)
    (hLeft : ∀ u ∈ pm.support, ∃ a, SimpleGraph.FinVertexLabeledGraph.parIso A B u = .inl a)
    (hfib : ∀ k a, a ∈ pmA.fiber k ↔
      (SimpleGraph.FinVertexLabeledGraph.parIso A B).symm (.inl a) ∈ pm.fiber k) :
    GraphIso (delEdgesBetween (parGraph A B) (pm.fiber i₀) (pm.support \ pm.fiber i₀))
      (parGraph (delEdgesBetween A (pmA.fiber i₀) (pmA.support \ pmA.fiber i₀)) B) := by
  let A' := delEdgesBetween A (pmA.fiber i₀) (pmA.support \ pmA.fiber i₀)
  let e1 := SimpleGraph.FinVertexLabeledGraph.parIso A B
  let e2 := SimpleGraph.FinVertexLabeledGraph.parIso A' B
  let eId : Fin A.card ⊕ Fin B.card ≃ Fin A'.card ⊕ Fin B.card := Equiv.refl _
  refine SimpleGraph.LabeledGraph.Iso.ofEquiv (e1.toEquiv.trans (eId.trans e2.toEquiv.symm)) ?_ ?_
  · intro u₀ v₀
    suffices ∀ u v : Fin (parGraph A B).card,
        (parGraph A' B).graph.Adj (e2.symm (eId (e1 u))) (e2.symm (eId (e1 v))) ↔
        (parGraph A B).graph.Adj u v ∧
          ¬ ((u ∈ pm.fiber i₀ ∧ v ∈ pm.support \ pm.fiber i₀) ∨
            (u ∈ pm.support \ pm.fiber i₀ ∧ v ∈ pm.fiber i₀)) from this u₀ v₀
    intro u v
    rw [← e2.map_adj_iff, e2.apply_symm_apply, e2.apply_symm_apply, ← e1.map_adj_iff]
    have hli : ∀ w a, e1 w = .inl a → (w ∈ pm.fiber i₀ ↔ a ∈ pmA.fiber i₀) ∧
        (w ∈ pm.support \ pm.fiber i₀ ↔ a ∈ pmA.support \ pmA.fiber i₀) := fun w a hw ↦ by
      have hw' : w = e1.symm (.inl a) := e1.injective (hw.trans (e1.apply_symm_apply _).symm)
      have hf : w ∈ pm.fiber i₀ ↔ a ∈ pmA.fiber i₀ := by rw [hfib i₀ a, ← hw']
      have hs : w ∈ pm.support ↔ a ∈ pmA.support := by
        rw [hw', PrimeModule.support_def, PrimeModule.support_def]
        simp only [Set.mem_iUnion, hfib]; rfl
      exact ⟨hf, by simp only [Set.mem_sdiff, hs, hf]⟩
    have hri : ∀ w b, e1 w = .inr b → w ∉ pm.fiber i₀ ∧ w ∉ pm.support \ pm.fiber i₀ :=
      fun w b hw ↦ ⟨(fun h ↦ by
          obtain ⟨_, ha⟩ := hLeft w (Set.mem_iUnion.mpr ⟨i₀, h⟩); rw [hw] at ha; cases ha),
        (fun h ↦ by obtain ⟨_, ha⟩ := hLeft w h.1; rw [hw] at ha; cases ha)⟩
    cases hu : e1 u with
    | inl au =>
      obtain ⟨huf, hur⟩ := hli u au hu
      cases hv : e1 v with
      | inl av =>
        obtain ⟨hvf, hvr⟩ := hli v av hv
        change A'.graph.Adj au av ↔ _
        rw [delEdgesBetween_adj, SimpleGraph.LabeledGraph.par_adj_inl, huf, hur, hvf, hvr]
      | inr bv =>
        change (A'.toLabeledGraph.par B.toLabeledGraph).graph.Adj (.inl au) (.inr bv) ↔ _
        simp
    | inr bu =>
      obtain ⟨huf, hur⟩ := hri u bu hu
      cases hv : e1 v with
      | inl av =>
        change (A'.toLabeledGraph.par B.toLabeledGraph).graph.Adj (.inr bu) (.inl av) ↔ _
        simp
      | inr bv =>
        obtain ⟨hvf, hvr⟩ := hri v bv hv
        change B.graph.Adj bu bv ↔ _
        rw [SimpleGraph.LabeledGraph.par_adj_inr]; tauto
  · intro u₀
    suffices ∀ u : Fin (parGraph A B).card,
        (parGraph A' B).toLabeledGraph.label (e2.symm (eId (e1 u))) =
        (parGraph A B).toLabeledGraph.label u from this u₀
    intro u; rw [← e2.map_label, e2.apply_symm_apply, ← e1.map_label]; cases e1 u <;> rfl

/-- Pulls deletion of cross-edges of a right-supported prime module across `parGraph`. -/
noncomputable def par_delEdges_right_iso (A B : Graph) {M : ℕ} {P : SimpleGraph (Fin M)}
    (pm : PrimeModule (parGraph A B) M P) (pmB : PrimeModule B M P) (i₀ : Fin M)
    (hRight : ∀ u ∈ pm.support, ∃ b, SimpleGraph.FinVertexLabeledGraph.parIso A B u = .inr b)
    (hfib : ∀ k b, b ∈ pmB.fiber k ↔
      (SimpleGraph.FinVertexLabeledGraph.parIso A B).symm (.inr b) ∈ pm.fiber k) :
    GraphIso (delEdgesBetween (parGraph A B) (pm.fiber i₀) (pm.support \ pm.fiber i₀))
      (parGraph A (delEdgesBetween B (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀))) := by
  let B' := delEdgesBetween B (pmB.fiber i₀) (pmB.support \ pmB.fiber i₀)
  let e1 := SimpleGraph.FinVertexLabeledGraph.parIso A B
  let e2 := SimpleGraph.FinVertexLabeledGraph.parIso A B'
  let eId : Fin A.card ⊕ Fin B.card ≃ Fin A.card ⊕ Fin B'.card := Equiv.refl _
  refine SimpleGraph.LabeledGraph.Iso.ofEquiv (e1.toEquiv.trans (eId.trans e2.toEquiv.symm)) ?_ ?_
  · intro u₀ v₀
    suffices ∀ u v : Fin (parGraph A B).card,
        (parGraph A B').graph.Adj (e2.symm (eId (e1 u))) (e2.symm (eId (e1 v))) ↔
        (parGraph A B).graph.Adj u v ∧
          ¬ ((u ∈ pm.fiber i₀ ∧ v ∈ pm.support \ pm.fiber i₀) ∨
            (u ∈ pm.support \ pm.fiber i₀ ∧ v ∈ pm.fiber i₀)) from this u₀ v₀
    intro u v
    rw [← e2.map_adj_iff, e2.apply_symm_apply, e2.apply_symm_apply, ← e1.map_adj_iff]
    have hri : ∀ w b, e1 w = .inr b → (w ∈ pm.fiber i₀ ↔ b ∈ pmB.fiber i₀) ∧
        (w ∈ pm.support \ pm.fiber i₀ ↔ b ∈ pmB.support \ pmB.fiber i₀) := fun w b hw ↦ by
      have hw' : w = e1.symm (.inr b) := e1.injective (hw.trans (e1.apply_symm_apply _).symm)
      have hf : w ∈ pm.fiber i₀ ↔ b ∈ pmB.fiber i₀ := by rw [hfib i₀ b, ← hw']
      have hs : w ∈ pm.support ↔ b ∈ pmB.support := by
        rw [hw', PrimeModule.support_def, PrimeModule.support_def]
        simp only [Set.mem_iUnion, hfib]; rfl
      exact ⟨hf, by simp only [Set.mem_sdiff, hs, hf]⟩
    have hli : ∀ w a, e1 w = .inl a → w ∉ pm.fiber i₀ ∧ w ∉ pm.support \ pm.fiber i₀ :=
      fun w a hw ↦ ⟨(fun h ↦ by
          obtain ⟨_, hb⟩ := hRight w (Set.mem_iUnion.mpr ⟨i₀, h⟩); rw [hw] at hb; cases hb),
        (fun h ↦ by obtain ⟨_, hb⟩ := hRight w h.1; rw [hw] at hb; cases hb)⟩
    cases hu : e1 u with
    | inl au =>
      obtain ⟨huf, hur⟩ := hli u au hu
      cases hv : e1 v with
      | inl av =>
        obtain ⟨hvf, hvr⟩ := hli v av hv
        change A.graph.Adj au av ↔ _
        rw [SimpleGraph.LabeledGraph.par_adj_inl]; tauto
      | inr bv =>
        change (A.toLabeledGraph.par B'.toLabeledGraph).graph.Adj (.inl au) (.inr bv) ↔ _
        simp
    | inr bu =>
      obtain ⟨huf, hur⟩ := hri u bu hu
      cases hv : e1 v with
      | inl av =>
        change (A.toLabeledGraph.par B'.toLabeledGraph).graph.Adj (.inr bu) (.inl av) ↔ _
        simp
      | inr bv =>
        obtain ⟨hvf, hvr⟩ := hri v bv hv
        change B'.graph.Adj bu bv ↔ _
        rw [delEdgesBetween_adj, SimpleGraph.LabeledGraph.par_adj_inr, huf, hur, hvf, hvr]
  · intro u₀
    suffices ∀ u : Fin (parGraph A B).card,
        (parGraph A B').toLabeledGraph.label (e2.symm (eId (e1 u))) =
        (parGraph A B).toLabeledGraph.label u from this u₀
    intro u; rw [← e2.map_label, e2.apply_symm_apply, ← e1.map_label]; cases e1 u <;> rfl

/-- Zero-measure elimination of a prime module spanning a `p↓` conclusion on
`skeletonCompose Qᶜ M₁`. -/
theorem pdr_elim_left_zeroMeasure (G : Graph) {n : ℕ} (Q : SimpleGraph (Fin n))
    (M₁ N₁ : Fin n → Graph) (hn : 4 ≤ n) (hM : ∀ i, 0 < (M₁ i).card) (k₀ : Fin n) :
    let S0 : Finset (Fin n) := {k₀}
    let eR := S0ᶜ.equivFin
    let M_rest := skeletonCompose (compose_subset_graph Qᶜ S0ᶜ)
      (fun a : Fin S0ᶜ.card ↦ M₁ (eR.symm a).1)
    ∃ c : GSplusChain (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁ i)))
      (parGraph (parGraph (M₁ k₀) M_rest) (skeletonCompose Q N₁)), c.measure G = 0 := by
  intro S0 eR M_rest
  let eS0 := S0.equivFin
  let N_rest := skeletonCompose (compose_subset_graph Q S0ᶜ)
    (fun a : Fin S0ᶜ.card ↦ N₁ (eR.symm a).1)
  have hSc_ne : 0 < S0ᶜ.card := by
    let k₁ : Fin n := if k₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hk₁ : k₁ ∈ S0ᶜ := by
      rw [Finset.mem_compl, Finset.mem_singleton]
      by_cases h0 : k₀.1 = 0 <;> simp [k₁, h0, Fin.ext_iff]; omega
    exact Finset.card_pos.mpr ⟨k₁, hk₁⟩
  have hMrest_pos : 0 < M_rest.card := by
    let eC := SimpleGraph.FinVertexLabeledGraph.composeIso (compose_subset_graph Qᶜ S0ᶜ)
      (fun a : Fin S0ᶜ.card ↦ M₁ (eR.symm a).1)
    let a0 : Fin S0ᶜ.card := ⟨0, hSc_ne⟩
    exact Fin.pos (eC.symm ⟨a0, ⟨0, hM (eR.symm a0).1⟩⟩)
  have hSplit1 := bigTens_split_subset_iso (fun i ↦ parGraph (M₁ i) (N₁ i)) S0
  have hSing_iso : GraphIso
      (bigTensGraph (fun a : Fin S0.card ↦ parGraph (M₁ (eS0.symm a).1) (N₁ (eS0.symm a).1)))
      (parGraph (M₁ k₀) (N₁ k₀)) := by
    let eB := SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin S0.card))
      (fun a : Fin S0.card ↦ parGraph (M₁ (eS0.symm a).1) (N₁ (eS0.symm a).1))
    let a0 : Fin S0.card := eS0 ⟨k₀, Finset.mem_singleton_self k₀⟩
    have ha0_eq : (eS0.symm a0).1 = k₀ := by simp [a0]
    have ha_uniq : ∀ a : Fin S0.card, a = a0 := fun a ↦
      eS0.symm.injective (Subtype.ext ((Finset.mem_singleton.mp (eS0.symm a).2).trans ha0_eq.symm))
    let eqv : ((a : Fin S0.card) × Fin (parGraph (M₁ (eS0.symm a).1) (N₁ (eS0.symm a).1)).card) ≃
        Fin (parGraph (M₁ k₀) (N₁ k₀)).card :=
      { toFun := fun ⟨a, u⟩ ↦ cast (by rw [Finset.mem_singleton.mp (eS0.symm a).2]) u
        invFun := fun u ↦ ⟨a0, cast (by rw [ha0_eq]) u⟩
        left_inv := fun ⟨a, u⟩ ↦ by
          apply Sigma.ext
          · exact (ha_uniq a).symm
          · exact (cast_heq _ _).trans (cast_heq _ _)
        right_inv := fun u ↦ eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)) }
    refine SimpleGraph.LabeledGraph.Iso.ofEquiv (eB.toEquiv.trans eqv) ?_ ?_
    · intro u₀ v₀
      suffices ∀ u v : Fin (SimpleGraph.FinVertexLabeledGraph.compose
          (⊤ : SimpleGraph (Fin S0.card))
          (fun a : Fin S0.card ↦ parGraph (M₁ (eS0.symm a).1) (N₁ (eS0.symm a).1))).card,
          (parGraph (M₁ k₀) (N₁ k₀)).graph.Adj (eqv (eB u)) (eqv (eB v)) ↔
          (SimpleGraph.FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin S0.card))
            (fun a : Fin S0.card ↦
              parGraph (M₁ (eS0.symm a).1) (N₁ (eS0.symm a).1))).graph.Adj u v from this u₀ v₀
      intro u v
      rw [← eB.map_adj_iff]
      rcases eB u with ⟨au, xu⟩; rcases eB v with ⟨av, xv⟩
      have h1 : au = a0 := ha_uniq au; have h2 : av = a0 := ha_uniq av
      subst h1; subst h2
      simp only [eqv, Equiv.coe_fn_mk, SimpleGraph.LabeledGraph.compose_adj, exists_prop,
        true_and, ne_eq, not_true_eq_false, false_and, or_false]
      exact cast_adj (congrArg (fun k ↦ parGraph (M₁ k) (N₁ k)) ha0_eq) _ xu xv
    · intro u₀
      suffices ∀ u : Fin (SimpleGraph.FinVertexLabeledGraph.compose
          (⊤ : SimpleGraph (Fin S0.card))
          (fun a : Fin S0.card ↦ parGraph (M₁ (eS0.symm a).1) (N₁ (eS0.symm a).1))).card,
          (parGraph (M₁ k₀) (N₁ k₀)).toLabeledGraph.label (eqv (eB u)) =
          (SimpleGraph.FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin S0.card))
            (fun a : Fin S0.card ↦
              parGraph (M₁ (eS0.symm a).1) (N₁ (eS0.symm a).1))).toLabeledGraph.label u
        from this u₀
      intro u
      rw [← eB.map_label]
      rcases eB u with ⟨au, xu⟩
      have h1 : au = a0 := ha_uniq au; subst h1
      exact cast_label (congrArg (fun k ↦ parGraph (M₁ k) (N₁ k)) ha0_eq) _ xu
  have hGdown := lem_g_down_zeroMeasure G (compose_subset_graph Qᶜ S0ᶜ)
    (fun a ↦ M₁ (eR.symm a).1) (fun a ↦ N₁ (eR.symm a).1)
    (fun a h0 ↦ False.elim (Nat.ne_of_gt (hM (eR.symm a).1) h0))
  obtain ⟨cRest, hcRest⟩ := hGdown
  have hCompl_eq : (compose_subset_graph Qᶜ S0ᶜ)ᶜ = compose_subset_graph Q S0ᶜ := by
    ext a b
    simp only [SimpleGraph.compl_adj, compose_subset_graph_adj]
    constructor
    · rintro ⟨hab, hnot⟩
      have hne : (eR.symm a).1 ≠ (eR.symm b).1 := fun h ↦ hab (eR.symm.injective (Subtype.ext h))
      by_contra hq; exact hnot ⟨hne, hq⟩
    · intro hq
      exact ⟨fun h ↦ Q.loopless.irrefl _ (h ▸ hq), fun h ↦ h.2 hq⟩
  let cRest' : GSplusChain
      (bigTensGraph (fun a : Fin S0ᶜ.card ↦ parGraph (M₁ (eR.symm a).1) (N₁ (eR.symm a).1)))
      (parGraph M_rest N_rest) :=
    cRest.isoRight (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl M_rest)
      (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hCompl_eq])))
  have hcRest' : cRest'.measure G = 0 := by simp [cRest', hcRest]
  let cUp : GSplusChain (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁ i)))
      (tensGraph (parGraph (M₁ k₀) (N₁ k₀)) (parGraph M_rest N_rest)) :=
    ((cRest'.plug (parGraph (M₁ k₀) (N₁ k₀)) Set.univ).isoLeft
      ((hSplit1.trans (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr hSing_iso
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl _))).trans
        (tensGraph_eq_plug_univ _ _))).isoRight (tensGraph_eq_plug_univ _ _).symm
  have hcUp : cUp.measure G = 0 := by
    simp only [cUp, GSplusChain.measure_isoRight, GSplusChain.measure_isoLeft,
      GSplusChain.measure_plug, hcRest']
  by_cases hNk0 : 0 < (N₁ k₀).card
  · let eN := SimpleGraph.FinVertexLabeledGraph.composeIso (compose_subset_graph Q S0ᶜ)
      (fun a : Fin S0ᶜ.card ↦ N₁ (eR.symm a).1)
    let SN : Set (Fin N_rest.card) := {v | Q.Adj k₀ (eR.symm (eN v).1).1}
    obtain ⟨cMid, hcMid⟩ :=
      tens_par_plug_zeroMeasure G (N₁ k₀) (M₁ k₀) N_rest M_rest SN hNk0 (hM k₀) hMrest_pos
    have hN_iso : GraphIso (contextPlug N_rest SN (N₁ k₀)) (skeletonCompose Q N₁) := by
      let ePl := SimpleGraph.FinVertexLabeledGraph.plugIso N_rest SN (N₁ k₀)
      let eAll := SimpleGraph.FinVertexLabeledGraph.composeIso Q N₁
      let toF : ((a : Fin S0ᶜ.card) × Fin (N₁ (eR.symm a).1).card) ⊕ Fin (N₁ k₀).card →
          ((k : Fin n) × Fin (N₁ k).card) := fun s ↦ match s with
        | .inl ⟨a, u⟩ => ⟨(eR.symm a).1, u⟩
        | .inr u => ⟨k₀, u⟩
      let invF : ((k : Fin n) × Fin (N₁ k).card) →
          ((a : Fin S0ᶜ.card) × Fin (N₁ (eR.symm a).1).card) ⊕ Fin (N₁ k₀).card := fun ⟨k, u⟩ ↦
        if h : k = k₀ then .inr (cast (by rw [h]) u)
        else .inl ⟨eR ⟨k, Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr h)⟩,
          cast (by rw [eR.symm_apply_apply]) u⟩
      let mid : (((a : Fin S0ᶜ.card) × Fin (N₁ (eR.symm a).1).card) ⊕ Fin (N₁ k₀).card) ≃
          ((k : Fin n) × Fin (N₁ k).card) :=
        { toFun := toF, invFun := invF
          left_inv := fun s ↦ by
            rcases s with ⟨a, u⟩ | u
            · dsimp only [toF, invF]
              have hne : (eR.symm a).1 ≠ k₀ :=
                Finset.mem_singleton.not.mp (Finset.mem_compl.mp (eR.symm a).2)
              simp only [hne, ↓reduceDIte]; congr 1; apply Sigma.ext
              · dsimp only; simp [eR.apply_symm_apply]
              · exact cast_heq _ _
            · dsimp only [toF, invF]; simp only [↓reduceDIte]; rfl
          right_inv := fun ⟨k, u⟩ ↦ by
            dsimp only [toF, invF]; by_cases h : k = k₀
            · subst h; simp only [↓reduceDIte]; rfl
            · simp only [h, ↓reduceDIte]; apply Sigma.ext
              · dsimp only; simp [eR.symm_apply_apply]
              · exact cast_heq _ _ }
      let eqv := ePl.toEquiv.trans
        ((Equiv.sumCongr eN.toEquiv (Equiv.refl _)).trans (mid.trans eAll.toEquiv.symm))
      have hmap : ∀ u, eAll (eqv u) = match ePl u with
          | .inl v => ⟨(eR.symm (eN v).1).1, (eN v).2⟩
          | .inr x => ⟨k₀, x⟩ := fun u ↦ by
        change eAll (eAll.symm (mid (Sum.map eN id (ePl u)))) = _
        rw [eAll.apply_symm_apply]; cases ePl u <;> rfl
      refine SimpleGraph.LabeledGraph.Iso.ofEquiv eqv ?_ ?_
      · intro u v
        rw [← eAll.map_adj_iff, hmap u, hmap v, ← ePl.map_adj_iff]
        cases ePl u with
        | inl vu =>
          cases ePl v with
          | inl vv =>
            dsimp only
            rw [SimpleGraph.LabeledGraph.plug_adj_inl_inl]
            dsimp only [N_rest]
            rw [← eN.map_adj_iff]
            rcases hu' : eN vu with ⟨au, xu⟩; rcases hv' : eN vv with ⟨av, xv⟩
            simp only [SimpleGraph.LabeledGraph.compose_adj, compose_subset_graph_adj]
            have hinj : (eR.symm au).1 = (eR.symm av).1 ↔ au = av :=
              ⟨fun h ↦ eR.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
            by_cases h : au = av
            · subst h
              simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
            · have h' : (eR.symm au).1 ≠ (eR.symm av).1 := fun he ↦ h (hinj.mp he)
              simp only [h, h', IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and]
              rfl
          | inr xv =>
            dsimp only
            rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
            have hne : (eR.symm (eN vu).1).1 ≠ k₀ :=
              Finset.mem_singleton.not.mp (Finset.mem_compl.mp (eR.symm (eN vu).1).2)
            simp only [SimpleGraph.LabeledGraph.compose_adj, hne, IsEmpty.exists_iff, false_or,
              ne_eq, not_false_eq_true, true_and, SN, Set.mem_ofPred_eq, Q.adj_comm]
        | inr xu =>
          cases ePl v with
          | inl vv =>
            dsimp only
            rw [SimpleGraph.LabeledGraph.plug_adj_inr_inl]
            have hne : k₀ ≠ (eR.symm (eN vv).1).1 :=
              Ne.symm (Finset.mem_singleton.not.mp (Finset.mem_compl.mp (eR.symm (eN vv).1).2))
            simp only [SimpleGraph.LabeledGraph.compose_adj, hne, IsEmpty.exists_iff, false_or,
              ne_eq, not_false_eq_true, true_and, SN, Set.mem_ofPred_eq]
          | inr xv =>
            dsimp only
            rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr]
            simp only [SimpleGraph.LabeledGraph.compose_adj, exists_prop, true_and, ne_eq,
              not_true_eq_false, false_and, or_false]
      · intro u
        rw [← eAll.map_label, hmap u, ← ePl.map_label]
        cases ePl u with
        | inl v =>
          rw [SimpleGraph.LabeledGraph.plug_label_inl]; dsimp only [N_rest]
          rw [← eN.map_label]; rfl
        | inr x => rfl
    let cMid' := (cMid.isoLeft (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.parComm)
      (SimpleGraph.FinVertexLabeledGraph.Iso.parComm))).isoRight
      ((SimpleGraph.FinVertexLabeledGraph.Iso.parComm).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) hN_iso))
    exact ⟨cUp.append cMid', by
      rw [GSplusChain.measure_append, hcUp, zero_add]
      simp [cMid', hcMid]⟩
  · have hNk0_eq : (N₁ k₀).card = 0 := Nat.eq_zero_of_not_pos hNk0
    have hPar0 : GraphIso (parGraph (M₁ k₀) (N₁ k₀)) (M₁ k₀) :=
      (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
        (isoEmptyOfCardZero hNk0_eq)).trans (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty _)
    have hN_iso : GraphIso N_rest (skeletonCompose Q N₁) := by
      let eN := SimpleGraph.FinVertexLabeledGraph.composeIso (compose_subset_graph Q S0ᶜ)
        (fun a : Fin S0ᶜ.card ↦ N₁ (eR.symm a).1)
      let eAll := SimpleGraph.FinVertexLabeledGraph.composeIso Q N₁
      let mid : ((a : Fin S0ᶜ.card) × Fin (N₁ (eR.symm a).1).card) ≃
          ((k : Fin n) × Fin (N₁ k).card) :=
        { toFun := fun ⟨a, u⟩ ↦ ⟨(eR.symm a).1, u⟩
          invFun := fun ⟨k, u⟩ ↦
            have hne : k ≠ k₀ := fun h ↦ by subst h; exact Fin.elim0 (hNk0_eq ▸ u)
            ⟨eR ⟨k, Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hne)⟩,
              cast (by rw [eR.symm_apply_apply]) u⟩
          left_inv := fun ⟨a, u⟩ ↦ by
            apply Sigma.ext
            · dsimp only; simp [eR.apply_symm_apply]
            · exact cast_heq _ _
          right_inv := fun ⟨k, u⟩ ↦ by
            apply Sigma.ext
            · dsimp only; simp [eR.symm_apply_apply]
            · exact cast_heq _ _ }
      refine SimpleGraph.LabeledGraph.Iso.ofEquiv
        (eN.toEquiv.trans (mid.trans eAll.toEquiv.symm)) ?_ ?_
      · intro u₀ v₀
        suffices ∀ u v : Fin (SimpleGraph.FinVertexLabeledGraph.compose
            (compose_subset_graph Q S0ᶜ) (fun a : Fin S0ᶜ.card ↦ N₁ (eR.symm a).1)).card,
            (SimpleGraph.FinVertexLabeledGraph.compose Q N₁).graph.Adj
              (eAll.symm (mid (eN u))) (eAll.symm (mid (eN v))) ↔
            (SimpleGraph.FinVertexLabeledGraph.compose (compose_subset_graph Q S0ᶜ)
              (fun a : Fin S0ᶜ.card ↦ N₁ (eR.symm a).1)).graph.Adj u v from this u₀ v₀
        intro u v
        rw [← eAll.map_adj_iff, eAll.apply_symm_apply, eAll.apply_symm_apply, ← eN.map_adj_iff]
        rcases eN u with ⟨au, xu⟩; rcases eN v with ⟨av, xv⟩
        simp only [mid, Equiv.coe_fn_mk, SimpleGraph.LabeledGraph.compose_adj,
          compose_subset_graph_adj]
        have hinj : (eR.symm au).1 = (eR.symm av).1 ↔ au = av :=
          ⟨fun h ↦ eR.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
        by_cases h : au = av
        · subst h
          simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
        · have h' : (eR.symm au).1 ≠ (eR.symm av).1 := fun he ↦ h (hinj.mp he)
          simp only [h, h', IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and]
          rfl
      · intro u₀
        suffices ∀ u : Fin (SimpleGraph.FinVertexLabeledGraph.compose
            (compose_subset_graph Q S0ᶜ) (fun a : Fin S0ᶜ.card ↦ N₁ (eR.symm a).1)).card,
            (SimpleGraph.FinVertexLabeledGraph.compose Q N₁).toLabeledGraph.label
              (eAll.symm (mid (eN u))) =
            (SimpleGraph.FinVertexLabeledGraph.compose (compose_subset_graph Q S0ᶜ)
              (fun a : Fin S0ᶜ.card ↦ N₁ (eR.symm a).1)).toLabeledGraph.label u from this u₀
        intro u; rw [← eAll.map_label, eAll.apply_symm_apply, ← eN.map_label]; rfl
    have hEmp_ne : (∅ : Set (Fin (parGraph M_rest N_rest).card)) ≠ Set.univ := fun heq ↦ by
      have hpos : 0 < (parGraph M_rest N_rest).card := by
        change 0 < (SimpleGraph.FinVertexLabeledGraph.par M_rest N_rest).card
        rw [SimpleGraph.FinVertexLabeledGraph.par_card]; exact Nat.add_pos_left hMrest_pos _
      exact (heq.symm ▸ Set.mem_univ (⟨0, hpos⟩ : Fin (parGraph M_rest N_rest).card) : _ ∈ ∅)
    let f1 : GraphIso (tensGraph (parGraph (M₁ k₀) (N₁ k₀)) (parGraph M_rest N_rest))
        (contextPlug unitGraph ∅ (tensGraph (parGraph M_rest N_rest) (M₁ k₀))) :=
      ((SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr hPar0
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.tensComm)).trans (isoPlugUnitEmpty _)
    let f2 : GraphIso (parGraph (parGraph (M₁ k₀) M_rest) (skeletonCompose Q N₁))
        (contextPlug unitGraph ∅ (contextPlug (parGraph M_rest N_rest) ∅ (M₁ k₀))) :=
      ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.parComm) hN_iso.symm).trans
        ((SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc).trans
          ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
              (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
              (SimpleGraph.FinVertexLabeledGraph.Iso.parComm)).trans
            ((SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc).symm.trans
              (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet _ _).symm)))).trans
        (isoPlugUnitEmpty _)
    exact ⟨cUp.snoc
      (.ssurStep unitGraph ∅ (parGraph M_rest N_rest) ∅ (M₁ k₀) hEmp_ne (hM k₀) f1 f2),
      by rw [GSplusChain.measure_snoc, hcUp, zero_add]; rfl⟩

end

end Papers.arxiv_2012_01102
