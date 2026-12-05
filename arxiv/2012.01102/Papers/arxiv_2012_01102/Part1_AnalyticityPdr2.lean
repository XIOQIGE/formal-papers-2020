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

public import Papers.arxiv_2012_01102.Part1_AnalyticityPdr

/-!
# Section 8: Inner `p↓` Commutation and Zero-Measure Elimination (Completion)

This module proves `step_pdr_inner`, handling both the left branch (`skeletonCompose Qᶜ M₁`,
where every `M₁ i` is nonempty) and the right branch (`skeletonCompose Q N₁`, where some `N₁ i`
may be empty).
-/

namespace Papers.arxiv_2012_01102

public section

/-! ### Helper: componentwise zero-measure chain on `bigTensGraph` -/

theorem bigTens_chain_zeroMeasure (G : Graph) {m : ℕ} (F H : Fin m → Graph)
    (hc : ∀ i : Fin m, ∃ c : GSplusChain (F i) (H i), c.measure G = 0) :
    ∃ c : GSplusChain (bigTensGraph F) (bigTensGraph H), c.measure G = 0 := by
  have haux : ∀ k : ℕ, k ≤ m →
      ∃ c : GSplusChain (bigTensGraph F)
        (bigTensGraph (fun i : Fin m ↦ if i.1 < k then H i else F i)), c.measure G = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : (fun i : Fin m ↦ if i.1 < 0 then H i else F i) = F := by
        funext i; simp
      exact ⟨.iso (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [heq])), by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨cPrev, hcPrev⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin m := ⟨k, hk⟩
      obtain ⟨ci, hci⟩ := hc idx
      let Mid : Fin m → Graph := fun i ↦ if i.1 < k then H i else F i
      let Mid' : Fin m → Graph := fun i ↦ if i.1 < k + 1 then H i else F i
      have hUpd1 : Function.update Mid idx (F idx) = Mid := by
        funext i; by_cases h : i = idx
        · subst h; simp [Mid, idx]
        · simp [Function.update_of_ne h]
      have hUpd2 : Function.update Mid idx (H idx) = Mid' := by
        funext i; by_cases h : i = idx
        · subst h; simp [Mid', idx]
        · have hne : i.1 ≠ k := fun he ↦ h (Fin.ext he)
          simp [Function.update_of_ne h, Mid, Mid', le_iff_lt_or_eq, hne]
      let e1 : GraphIso (bigTensGraph Mid)
          (contextPlug (skeletonCompose (⊤ : SimpleGraph (Fin m))
            (Function.update Mid idx unitGraph))
            {v | (⊤ : SimpleGraph (Fin m)).Adj (finSigmaFinEquiv.symm v).1 idx} (F idx)) :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
          (by rw [hUpd1]; exact (LinearLogic.graphBigTens_def Mid).symm)).symm.trans
          (composeUpdateAsPlugIso (⊤ : SimpleGraph (Fin m)) Mid idx (F idx))
      let e2 : GraphIso
          (contextPlug (skeletonCompose (⊤ : SimpleGraph (Fin m))
            (Function.update Mid idx unitGraph))
            {v | (⊤ : SimpleGraph (Fin m)).Adj (finSigmaFinEquiv.symm v).1 idx} (H idx))
          (bigTensGraph Mid') :=
        (composeUpdateAsPlugIso (⊤ : SimpleGraph (Fin m)) Mid idx (H idx)).symm.trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
            (by rw [hUpd2]; exact (LinearLogic.graphBigTens_def Mid').symm))
      let cStep : GSplusChain (bigTensGraph Mid) (bigTensGraph Mid') :=
        ((ci.plug _ _).isoLeft e1).isoRight e2
      exact ⟨cPrev.append cStep, by
        rw [GSplusChain.measure_append, hcPrev, zero_add]
        simp only [cStep, GSplusChain.measure_isoRight, GSplusChain.measure_isoLeft,
          GSplusChain.measure_plug, hci]⟩
  obtain ⟨cAll, hcAll⟩ := haux m le_rfl
  have heq : (fun i : Fin m ↦ if i.1 < m then H i else F i) = H := by
    funext i; simp [i.2]
  exact ⟨cAll.isoRight (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [heq])),
    by simp [hcAll]⟩

/-! ### Helper: decomposing a prime module in `skeletonCompose Q F` -/

/-- For a prime module `pm` in `skeletonCompose Q F` where `Q` is prime and every `F i` is
nonempty, either `pm.support` lies inside a single child `V_{k₀}`, or `pm.fiber` is a bijection
onto the child modules `{V_k}`. -/
private theorem primeModule_compose_prime_all_pos {n : ℕ} (Q : SimpleGraph (Fin n))
    (F : Fin n → Graph) (hQ : Q.IsPrimeGraph) (hF : ∀ i, 0 < (F i).card)
    {M : ℕ} {P : SimpleGraph (Fin M)} (pm : PrimeModule (skeletonCompose Q F) M P) :
    let e := SimpleGraph.FinVertexLabeledGraph.composeIso Q F
    (∃ k₀ : Fin n, pm.support ⊆ {v | (e v).1 = k₀}) ∨
    (∃ σ : Fin M ≃ Fin n, ∀ j : Fin M, pm.fiber j = {v | (e v).1 = σ j}) := by
  classical
  intro e
  by_cases hSingle : ∃ k₀ : Fin n, pm.support ⊆ {v | (e v).1 = k₀}
  · exact Or.inl hSingle
  · right
    have hChildTrich : ∀ k : Fin n,
        Disjoint pm.support {v | (e v).1 = k} ∨
        ∃ j : Fin M, {v | (e v).1 = k} ⊆ pm.fiber j := fun k ↦ by
      rcases primeModule_trichotomy pm (compose_child_isModule Q F k) with h | h | ⟨j, hj⟩
      · exact Or.inl h.symm
      · exact False.elim (hSingle ⟨k, h⟩)
      · exact Or.inr ⟨j, hj⟩
    let K : Fin M → Set (Fin n) := fun j ↦ {k | {v | (e v).1 = k} ⊆ pm.fiber j}
    let In : Set (Fin n) := ⋃ j : Fin M, K j
    have hK_ne : ∀ j : Fin M, (K j).Nonempty := fun j ↦ by
      obtain ⟨v, hv⟩ := pm.nonempty j
      let k := (e v).1
      refine ⟨k, ?_⟩
      rcases hChildTrich k with hDisj | ⟨j', hj'⟩
      · exact False.elim (hDisj.le_bot ⟨Set.mem_iUnion.mpr ⟨j, hv⟩, rfl⟩)
      · have hjj' : j' = j := by
          by_contra hne
          exact (pm.disjoint j' j hne).le_bot ⟨hj' rfl, hv⟩
        exact hjj' ▸ hj'
    have hK_disj : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → Disjoint (K j₁) (K j₂) := fun j₁ j₂ hne ↦
      Set.disjoint_left.mpr fun k h₁ h₂ ↦ by
        have hmem : (e (e.symm ⟨k, ⟨0, hF k⟩⟩)).1 = k := by rw [e.apply_symm_apply]
        exact (pm.disjoint j₁ j₂ hne).le_bot ⟨h₁ hmem, h₂ hmem⟩
    have hIn_mod : Q.IsModule In := by
      intro z hz u v hu hv
      have hzu : z ≠ u := fun h ↦ hz (h ▸ hu)
      have hzv : z ≠ v := fun h ↦ hz (h ▸ hv)
      let vz := e.symm ⟨z, ⟨0, hF z⟩⟩
      let vu := e.symm ⟨u, ⟨0, hF u⟩⟩
      let vv := e.symm ⟨v, ⟨0, hF v⟩⟩
      have hvz : vz ∉ pm.support := by
        rcases hChildTrich z with hDisj | ⟨j, hj⟩
        · exact fun hm ↦ hDisj.le_bot ⟨hm, by change (e vz).1 = z; rw [e.apply_symm_apply]⟩
        · exact False.elim (hz (Set.mem_iUnion.mpr ⟨j, hj⟩))
      have hvu : vu ∈ pm.support := by
        rcases Set.mem_iUnion.mp hu with ⟨j, hj⟩
        exact Set.mem_iUnion.mpr ⟨j, hj (by change (e vu).1 = u; rw [e.apply_symm_apply])⟩
      have hvv : vv ∈ pm.support := by
        rcases Set.mem_iUnion.mp hv with ⟨j, hj⟩
        exact Set.mem_iUnion.mpr ⟨j, hj (by change (e vv).1 = v; rw [e.apply_symm_apply])⟩
      have hm := pm.isModule hvz hvu hvv
      rw [← e.map_adj_iff, ← e.map_adj_iff] at hm
      simp only [vz, vu, vv, e.apply_symm_apply, SimpleGraph.LabeledGraph.compose_adj,
        hzu, hzv, IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and] at hm
      exact hm
    have hIn_univ : In = Set.univ := by
      rcases hQ hIn_mod with hUniv | hSub
      · exact hUniv
      · let j0 : Fin M := ⟨0, by have := pm.hn; omega⟩
        let j1 : Fin M := ⟨1, by have := pm.hn; omega⟩
        have h0 : j0 ≠ j1 := by
          intro h; have := congrArg Fin.val h; simp [j0, j1] at this
        obtain ⟨k₀, hk₀⟩ := hK_ne j0
        obtain ⟨k₁, hk₁⟩ := hK_ne j1
        have heq := hSub (Set.mem_iUnion.mpr ⟨j0, hk₀⟩) (Set.mem_iUnion.mpr ⟨j1, hk₁⟩)
        exact False.elim ((hK_disj j0 j1 h0).le_bot ⟨hk₀, heq ▸ hk₁⟩)
    have hK_sub : ∀ j : Fin M, (K j).Subsingleton := fun j ↦ by
      have hKj_mod : Q.IsModule (K j) := by
        intro z hz u v hu hv
        have hzu : z ≠ u := fun h ↦ hz (h ▸ hu)
        have hzv : z ≠ v := fun h ↦ hz (h ▸ hv)
        let vz := e.symm ⟨z, ⟨0, hF z⟩⟩
        let vu := e.symm ⟨u, ⟨0, hF u⟩⟩
        let vv := e.symm ⟨v, ⟨0, hF v⟩⟩
        have hvz : vz ∉ pm.fiber j := by
          have hzIn : z ∈ In := hIn_univ ▸ Set.mem_univ z
          rcases Set.mem_iUnion.mp hzIn with ⟨j', hj'⟩
          have hne : j' ≠ j := fun h ↦ hz (h ▸ hj')
          exact fun hm ↦ (pm.disjoint j' j hne).le_bot
            ⟨hj' (by change (e vz).1 = z; rw [e.apply_symm_apply]), hm⟩
        have hm := pm.fiber_isModule j hvz
          (hu (by change (e vu).1 = u; rw [e.apply_symm_apply]))
          (hv (by change (e vv).1 = v; rw [e.apply_symm_apply]))
        rw [← e.map_adj_iff, ← e.map_adj_iff] at hm
        simp only [vz, vu, vv, e.apply_symm_apply, SimpleGraph.LabeledGraph.compose_adj,
          hzu, hzv, IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and] at hm
        exact hm
      rcases hQ hKj_mod with hUniv | hSub
      · let j' : Fin M := if j.1 = 0 then ⟨1, by have := pm.hn; omega⟩
          else ⟨0, by have := pm.hn; omega⟩
        have hne : j ≠ j' := by
          intro h; by_cases h0 : j.1 = 0 <;> simp [j', h0, Fin.ext_iff] at h
        obtain ⟨k', hk'⟩ := hK_ne j'
        exact False.elim ((hK_disj j j' hne).le_bot ⟨hUniv ▸ Set.mem_univ k', hk'⟩)
      · exact hSub
    let f : Fin M → Fin n := fun j ↦ (hK_ne j).choose
    have hf_mem : ∀ j, f j ∈ K j := fun j ↦ (hK_ne j).choose_spec
    have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
      by_contra hne
      exact (hK_disj j₁ j₂ hne).le_bot ⟨hf_mem j₁, heq ▸ hf_mem j₂⟩
    have hf_surj : Function.Surjective f := fun k ↦ by
      have hk : k ∈ In := hIn_univ ▸ Set.mem_univ k
      rcases Set.mem_iUnion.mp hk with ⟨j, hj⟩
      exact ⟨j, hK_sub j (hf_mem j) hj⟩
    refine ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun j ↦ ?_⟩
    ext v; constructor
    · intro hv
      have hk : (e v).1 ∈ In := hIn_univ ▸ Set.mem_univ _
      rcases Set.mem_iUnion.mp hk with ⟨j', hj'⟩
      have hjj' : j' = j := by
        by_contra hne
        exact (pm.disjoint j' j hne).le_bot ⟨hj' rfl, hv⟩
      subst hjj'
      exact hK_sub j' hj' (hf_mem j')
    · intro hv
      exact hf_mem j hv

/-! ### Helper: nested `skeletonCompose` associativity isomorphisms -/

/-- Deleting edges between child `k₀` and all other children in `skeletonCompose Qᶜ M₁` yields
`parGraph (M₁ k₀) (skeletonCompose (compose_subset_graph Qᶜ ({k₀}ᶜ)) M₁)`. -/
private noncomputable def delEdges_compose_single_iso {n : ℕ} (Q : SimpleGraph (Fin n))
    (M₁ : Fin n → Graph) (k₀ : Fin n) :
    let e := SimpleGraph.FinVertexLabeledGraph.composeIso Qᶜ M₁
    let S : Finset (Fin n) := ({k₀} : Finset (Fin n))ᶜ
    let eR := S.equivFin
    let M_rest := skeletonCompose (compose_subset_graph Qᶜ S)
      (fun a : Fin S.card ↦ M₁ (eR.symm a).1)
    GraphIso
      (delEdgesBetween (skeletonCompose Qᶜ M₁) {v | (e v).1 = k₀}
        (Set.univ \ {v | (e v).1 = k₀}))
      (parGraph (M₁ k₀) M_rest) := by
  intro e S eR M_rest
  let ePar := SimpleGraph.FinVertexLabeledGraph.parIso (M₁ k₀) M_rest
  let eRest := SimpleGraph.FinVertexLabeledGraph.composeIso
    (compose_subset_graph Qᶜ S) (fun a : Fin S.card ↦ M₁ (eR.symm a).1)
  have hmemS : ∀ {k : Fin n}, k ≠ k₀ → k ∈ S := fun h ↦ by
    simp only [S, Finset.mem_compl, Finset.mem_singleton]; exact h
  have hneS : ∀ a : Fin S.card, (eR.symm a).1 ≠ k₀ := fun a ↦ by
    have hm := (eR.symm a).2
    simp only [S, Finset.mem_compl, Finset.mem_singleton] at hm
    exact hm
  let toF : ((k : Fin n) × Fin (M₁ k).card) →
      Fin (M₁ k₀).card ⊕ ((a : Fin S.card) × Fin (M₁ (eR.symm a).1).card) :=
    fun ⟨k, x⟩ ↦
      if h : k = k₀ then .inl (cast (by rw [h]) x)
      else .inr ⟨eR ⟨k, hmemS h⟩, cast (by rw [eR.symm_apply_apply]) x⟩
  let invF : (Fin (M₁ k₀).card ⊕ ((a : Fin S.card) × Fin (M₁ (eR.symm a).1).card)) →
      ((k : Fin n) × Fin (M₁ k).card) := fun s ↦ match s with
    | .inl x => ⟨k₀, x⟩
    | .inr ⟨a, x⟩ => ⟨(eR.symm a).1, x⟩
  let mid : ((k : Fin n) × Fin (M₁ k).card) ≃
      (Fin (M₁ k₀).card ⊕ ((a : Fin S.card) × Fin (M₁ (eR.symm a).1).card)) :=
    { toFun := toF, invFun := invF
      left_inv := fun ⟨k, x⟩ ↦ by
        dsimp only [toF, invF]; by_cases h : k = k₀
        · subst h; simp only [↓reduceDIte]; rfl
        · simp only [h, ↓reduceDIte]; apply Sigma.ext
          · simp [eR.symm_apply_apply]
          · exact cast_heq _ _
      right_inv := fun s ↦ by
        rcases s with x | ⟨a, x⟩
        · dsimp only [toF, invF]; simp only [↓reduceDIte]; rfl
        · dsimp only [toF, invF]
          have hne : (eR.symm a).1 ≠ k₀ := hneS a
          simp only [hne, ↓reduceDIte]; congr 1; apply Sigma.ext
          · simp [Subtype.coe_eta, eR.apply_symm_apply]
          · exact cast_heq _ _ }
  let eqv := e.toEquiv.trans
    (mid.trans ((Equiv.sumCongr (Equiv.refl _) eRest.toEquiv.symm).trans ePar.toEquiv.symm))
  have hback : ∀ u, e (eqv.symm u) = match ePar u with
      | .inl x => ⟨k₀, x⟩
      | .inr r => ⟨(eR.symm (eRest r).1).1, (eRest r).2⟩ := fun u ↦ by
    change e (e.symm (mid.symm (Sum.map id eRest (ePar u)))) = _
    rw [e.apply_symm_apply]; cases ePar u <;> rfl
  refine SimpleGraph.LabeledGraph.Iso.symm (SimpleGraph.LabeledGraph.Iso.ofEquiv eqv.symm ?_ ?_)
  · intro u v
    have hadj := delEdgesBetween_adj (skeletonCompose Qᶜ M₁)
      {v | (e v).1 = k₀} (Set.univ \ {v | (e v).1 = k₀}) (eqv.symm u) (eqv.symm v)
    change (delEdgesBetween (skeletonCompose Qᶜ M₁)
      {v | (e v).1 = k₀} (Set.univ \ {v | (e v).1 = k₀})).graph.Adj (eqv.symm u) (eqv.symm v) ↔ _
    have hmem : ∀ w, eqv.symm w ∈ {v | (e v).1 = k₀} ↔ (e (eqv.symm w)).1 = k₀ :=
      fun _ ↦ Iff.rfl
    have hdiff : ∀ w, eqv.symm w ∈ Set.univ \ {v | (e v).1 = k₀} ↔ (e (eqv.symm w)).1 ≠ k₀ :=
      fun _ ↦ by simp only [Set.mem_sdiff, Set.mem_univ, true_and]; rfl
    rw [hadj, ← e.map_adj_iff, ← ePar.map_adj_iff, hmem u, hmem v, hdiff u, hdiff v,
      hback u, hback v]
    cases hu : ePar u with
    | inl xu =>
      cases hv : ePar v with
      | inl xv =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.par_adj_inl]
        simp only [SimpleGraph.LabeledGraph.compose_adj, exists_prop, true_and, ne_eq,
          not_true_eq_false, false_and, or_false, and_false, or_self, not_false_eq_true, and_true]
      | inr rv =>
        dsimp only; simp [hneS]
    | inr ru =>
      cases hv : ePar v with
      | inl xv =>
        dsimp only; simp [hneS]
      | inr rv =>
        dsimp only
        rw [SimpleGraph.LabeledGraph.par_adj_inr, ← eRest.map_adj_iff]
        have h1 : (eR.symm (eRest ru).1).1 ≠ k₀ := hneS (eRest ru).1
        have h2 : (eR.symm (eRest rv).1).1 ≠ k₀ := hneS (eRest rv).1
        simp only [h1, h2, false_and, and_false, or_self, not_false_eq_true, and_true]
        rcases eRest ru with ⟨au, xu⟩; rcases eRest rv with ⟨av, xv⟩
        simp only [SimpleGraph.LabeledGraph.compose_adj, compose_subset_graph_adj]
        have hinj : (eR.symm au).1 = (eR.symm av).1 ↔ au = av :=
          ⟨fun h ↦ eR.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
        by_cases h : au = av
        · subst h; simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
        · have h' : (eR.symm au).1 ≠ (eR.symm av).1 := fun he ↦ h (hinj.mp he)
          simp only [h, h', IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and]
          rfl
  · intro u
    change (skeletonCompose Qᶜ M₁).toLabeledGraph.label (eqv.symm u) = _
    rw [← e.map_label, hback u, ← ePar.map_label]
    cases ePar u with
    | inl x => rfl
    | inr r => rw [SimpleGraph.LabeledGraph.par_label_inr, ← eRest.map_label]; rfl

/-- Deleting edges between fiber `i₀` and the remaining support of a prime module `pm` whose
support lies in child `k₀` of `skeletonCompose Q F` is isomorphic to updating child `k₀` in place
using the pulled-back prime module `pmK`. -/
private noncomputable def delEdges_compose_subChild_iso {n : ℕ} (Q : SimpleGraph (Fin n))
    (F : Fin n → Graph) (k₀ : Fin n) {M : ℕ} {P : SimpleGraph (Fin M)}
    (pm : PrimeModule (skeletonCompose Q F) M P) (pmK : PrimeModule (F k₀) M P) (i₀ : Fin M)
    (hSubK : pm.support ⊆ {v | (SimpleGraph.FinVertexLabeledGraph.composeIso Q F v).1 = k₀})
    (hfib : ∀ j x, x ∈ pmK.fiber j ↔
      (SimpleGraph.FinVertexLabeledGraph.composeIso Q F).symm ⟨k₀, x⟩ ∈ pm.fiber j) :
    GraphIso (delEdgesBetween (skeletonCompose Q F) (pm.fiber i₀) (pm.support \ pm.fiber i₀))
      (skeletonCompose Q
        (Function.update F k₀ (delEdgesBetween (F k₀) (pmK.fiber i₀)
          (pmK.support \ pmK.fiber i₀)))) := by
  let F' := Function.update F k₀ (delEdgesBetween (F k₀) (pmK.fiber i₀)
    (pmK.support \ pmK.fiber i₀))
  let e1 := SimpleGraph.FinVertexLabeledGraph.composeIso Q F
  let e2 := SimpleGraph.FinVertexLabeledGraph.composeIso Q F'
  let hcard : ∀ i : Fin n, (F i).card = (F' i).card := fun i ↦ by
    by_cases h : i = k₀
    · subst h; simp only [F', Function.update_self, delEdgesBetween_card]
    · simp only [F', Function.update_of_ne h]
  let eqSig : (i : Fin n) × Fin (F i).card ≃ (i : Fin n) × Fin (F' i).card :=
    Equiv.sigmaCongrRight fun i ↦ finCongr (hcard i)
  have hAdjCong : ∀ (G₁ G₂ : Graph) (h : G₁ = G₂) (hc : G₁.card = G₂.card)
      (a b : Fin G₁.card),
      G₂.toLabeledGraph.graph.Adj (finCongr hc a) (finCongr hc b) ↔
        G₁.toLabeledGraph.graph.Adj a b := fun _ _ h _ _ _ ↦ by subst h; rfl
  have hLblCong : ∀ (G₁ G₂ : Graph) (h : G₁ = G₂) (hc : G₁.card = G₂.card) (a : Fin G₁.card),
      G₂.toLabeledGraph.label (finCongr hc a) = G₁.toLabeledGraph.label a :=
    fun _ _ h _ _ ↦ by subst h; rfl
  refine SimpleGraph.LabeledGraph.Iso.ofEquiv
    (e1.toEquiv.trans (eqSig.trans e2.toEquiv.symm)) ?_ ?_
  · intro u₀ v₀
    suffices ∀ u v : Fin (skeletonCompose Q F).card,
        (skeletonCompose Q F').graph.Adj (e2.symm (eqSig (e1 u)))
          (e2.symm (eqSig (e1 v))) ↔
        (skeletonCompose Q F).graph.Adj u v ∧
          ¬ ((u ∈ pm.fiber i₀ ∧ v ∈ pm.support \ pm.fiber i₀) ∨
            (u ∈ pm.support \ pm.fiber i₀ ∧ v ∈ pm.fiber i₀)) from this u₀ v₀
    intro u v
    rw [← e2.map_adj_iff, e2.apply_symm_apply, e2.apply_symm_apply, ← e1.map_adj_iff]
    have hmem_k0 : ∀ w xu, e1 w = ⟨k₀, xu⟩ →
        (w ∈ pm.fiber i₀ ↔ xu ∈ pmK.fiber i₀) ∧
        (w ∈ pm.support \ pm.fiber i₀ ↔ xu ∈ pmK.support \ pmK.fiber i₀) := fun w xu hw ↦ by
      have hw' : e1.symm ⟨k₀, xu⟩ = w := e1.injective ((e1.apply_symm_apply _).trans hw.symm)
      have hfj : ∀ j, w ∈ pm.fiber j ↔ xu ∈ pmK.fiber j := fun j ↦ by
        rw [hfib j xu, hw']
      have hs : w ∈ pm.support ↔ xu ∈ pmK.support := by
        simp only [PrimeModule.support_def, Set.mem_iUnion, hfj]
      exact ⟨hfj i₀, by simp only [Set.mem_sdiff, hs, hfj i₀]⟩
    have hnot_k0 : ∀ w k x, k ≠ k₀ → e1 w = ⟨k, x⟩ →
        w ∉ pm.fiber i₀ ∧ w ∉ pm.support \ pm.fiber i₀ := fun w k x hk hw ↦
      ⟨fun hm ↦ hk (by
          have hsub : (e1 w).1 = k₀ := hSubK (Set.mem_iUnion.mpr ⟨i₀, hm⟩)
          rw [hw] at hsub; exact hsub),
        fun ⟨hm, _⟩ ↦ hk (by
          have hsub : (e1 w).1 = k₀ := hSubK hm
          rw [hw] at hsub; exact hsub)⟩
    rcases hu : e1 u with ⟨ku, xu⟩; rcases hv : e1 v with ⟨kv, xv⟩
    simp only [eqSig, Equiv.sigmaCongrRight_apply, SimpleGraph.LabeledGraph.compose_adj]
    by_cases hukv : ku = kv
    · subst hukv
      by_cases hk : ku = k₀
      · subst hk
        obtain ⟨huf, hur⟩ := hmem_k0 u xu hu; obtain ⟨hvf, hvr⟩ := hmem_k0 v xv hv
        simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
        have hF' := hAdjCong (delEdgesBetween (F ku) (pmK.fiber i₀)
          (pmK.support \ pmK.fiber i₀)) (F' ku) (Function.update_self ku _ F).symm
          (hcard ku) xu xv
        exact hF'.trans ((delEdgesBetween_adj _ _ _ xu xv).trans (by rw [huf, hur, hvf, hvr]))
      · obtain ⟨huf, hur⟩ := hnot_k0 u ku xu hk hu
        simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
        have hF' := hAdjCong (F ku) (F' ku) (Function.update_of_ne hk _ F).symm
          (hcard ku) xu xv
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
      exact hLblCong (delEdgesBetween (F k) (pmK.fiber i₀) (pmK.support \ pmK.fiber i₀))
        (F' k) (Function.update_self k _ F).symm (hcard k) x
    · exact hLblCong (F k) (F' k) (Function.update_of_ne hk _ F).symm (hcard k) x

/-! ### Left branch and single-child right branch of `step_pdr_inner` -/

theorem step_pdr_inner_left (G : Graph) {n : ℕ} (Q : SimpleGraph (Fin n)) (M₁ N₁ : Fin n → Graph)
    (hn : 4 ≤ n) (hQ : Q.IsPrimeGraph) (hM : ∀ i, 0 < (M₁ i).card)
    {M : ℕ} {P : SimpleGraph (Fin M)}
    (pmY : PrimeModule (parGraph (skeletonCompose Qᶜ M₁) (skeletonCompose Q N₁)) M P)
    (i₀ : Fin M)
    (hLeft : ∀ u ∈ pmY.support, ∃ a,
      SimpleGraph.FinVertexLabeledGraph.parIso (skeletonCompose Qᶜ M₁) (skeletonCompose Q N₁) u =
        .inl a) :
    (∃ (pmX : PrimeModule (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁ i))) M P)
      (c : GSplusChain
        (delEdgesBetween (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁ i)))
          (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
        (delEdgesBetween (parGraph (skeletonCompose Qᶜ M₁) (skeletonCompose Q N₁))
          (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))),
      c.measure G = 0) ∨
    (∃ c : GSplusChain
      (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁ i)))
      (delEdgesBetween (parGraph (skeletonCompose Qᶜ M₁) (skeletonCompose Q N₁))
        (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀)),
      c.measure G = 0) := by
  classical
  let L := skeletonCompose Qᶜ M₁
  let R := skeletonCompose Q N₁
  let ePar := SimpleGraph.FinVertexLabeledGraph.parIso L R
  let fibL : Fin M → Set (Fin L.card) := fun k ↦ {a | ePar.symm (.inl a) ∈ pmY.fiber k}
  let pmL : PrimeModule L M P :=
    { hn := pmY.hn, hP := pmY.hP, fiber := fibL
      nonempty := fun k ↦ by
        obtain ⟨v, hv⟩ := pmY.nonempty k
        obtain ⟨a, ha⟩ := hLeft v (Set.mem_iUnion.mpr ⟨k, hv⟩)
        exact ⟨a, by
          change ePar.symm (.inl a) ∈ pmY.fiber k
          rwa [ePar.injective ((ePar.apply_symm_apply _).trans ha.symm)]⟩
      disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun a hi hj ↦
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
  let eL := SimpleGraph.FinVertexLabeledGraph.composeIso Qᶜ M₁
  rcases primeModule_compose_prime_all_pos Qᶜ M₁ (primeGraph_compl hQ) hM pmL with
      ⟨k₀, hSubK⟩ | ⟨σ, hFibEq⟩
  · -- Branch 1a: `pmL.support ⊆ V_{k₀}` → Commute across `p↓`!
    left
    let fibM : Fin M → Set (Fin (M₁ k₀).card) :=
      fun j ↦ {x | eL.symm ⟨k₀, x⟩ ∈ pmL.fiber j}
    let pmM : PrimeModule (M₁ k₀) M P :=
      { hn := pmL.hn, hP := pmL.hP, fiber := fibM
        nonempty := fun j ↦ by
          obtain ⟨v, hv⟩ := pmL.nonempty j
          have hk : (eL v).1 = k₀ := hSubK (Set.mem_iUnion.mpr ⟨j, hv⟩)
          refine ⟨cast (by rw [hk]) (eL v).2, ?_⟩
          change eL.symm ⟨k₀, cast (by rw [hk]) (eL v).2⟩ ∈ pmL.fiber j
          have hsig : (⟨k₀, cast (by rw [hk]) (eL v).2⟩ : (k : Fin n) × Fin (M₁ k).card) = eL v :=
            Sigma.ext hk.symm (cast_heq _ _)
          rw [hsig, eL.symm_apply_apply]; exact hv
        disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun x hi hj ↦
          (pmL.disjoint i j hij).le_bot ⟨hi, hj⟩
        cross_adj := fun i j hij u hu v hv ↦ by
          have := pmL.cross_adj i j hij _ hu _ hv
          rw [← eL.map_adj_iff, eL.apply_symm_apply, eL.apply_symm_apply] at this
          simpa only [SimpleGraph.LabeledGraph.compose_adj, exists_prop, true_and, ne_eq,
            not_true_eq_false, false_and, or_false] using this
        isModule := fun {z} hz {u v} hu hv ↦ by
          rcases Set.mem_iUnion.mp hu with ⟨ku, hku⟩; rcases Set.mem_iUnion.mp hv with ⟨kv, hkv⟩
          have hzout : eL.symm ⟨k₀, z⟩ ∉ pmL.support := fun hm ↦ by
            rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hz (Set.mem_iUnion.mpr ⟨k, hk⟩)
          have hm := pmL.isModule hzout (Set.mem_iUnion.mpr ⟨ku, hku⟩)
            (Set.mem_iUnion.mpr ⟨kv, hkv⟩)
          rw [← eL.map_adj_iff, ← eL.map_adj_iff, eL.apply_symm_apply, eL.apply_symm_apply,
            eL.apply_symm_apply] at hm
          simpa only [SimpleGraph.LabeledGraph.compose_adj, exists_prop, true_and, ne_eq,
            not_true_eq_false, false_and, or_false] using hm }
    let eParK := SimpleGraph.FinVertexLabeledGraph.parIso (M₁ k₀) (N₁ k₀)
    let pmParK : PrimeModule (parGraph (M₁ k₀) (N₁ k₀)) M P :=
      { hn := pmM.hn, hP := pmM.hP
        fiber := fun j ↦ {v | ∃ x ∈ pmM.fiber j, eParK v = .inl x}
        nonempty := fun j ↦ by
          obtain ⟨x, hx⟩ := pmM.nonempty j
          exact ⟨eParK.symm (.inl x), x, hx, eParK.apply_symm_apply _⟩
        disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun v ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩ ↦ by
          rw [h₁] at h₂; cases Sum.inl.inj h₂; exact (pmM.disjoint i j hij).le_bot ⟨hx₁, hx₂⟩
        cross_adj := fun i j hij u ⟨xu, hxu, hu⟩ v ⟨xv, hxv, hv⟩ ↦ by
          rw [← eParK.map_adj_iff, hu, hv, SimpleGraph.LabeledGraph.par_adj_inl]
          exact pmM.cross_adj i j hij xu hxu xv hxv
        isModule := fun {z} hz {u v} hu hv ↦ by
          rcases Set.mem_iUnion.mp hu with ⟨ku, xu, hxu, hzu⟩
          rcases Set.mem_iUnion.mp hv with ⟨kv, xv, hxv, hzv⟩
          rw [← eParK.map_adj_iff, ← eParK.map_adj_iff, hzu, hzv]
          cases hz' : eParK z with
          | inr _ => simp
          | inl xz =>
            rw [SimpleGraph.LabeledGraph.par_adj_inl, SimpleGraph.LabeledGraph.par_adj_inl]
            have hxz : xz ∉ pmM.support := fun hm ↦ by
              rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
              exact hz (Set.mem_iUnion.mpr ⟨k, xz, hk, hz'⟩)
            exact pmM.isModule hxz (Set.mem_iUnion.mpr ⟨ku, hxu⟩)
              (Set.mem_iUnion.mpr ⟨kv, hxv⟩) }
    let pmX := primeModuleComposeChild (⊤ : SimpleGraph (Fin n))
      (fun i ↦ parGraph (M₁ i) (N₁ i)) k₀ pmParK
    let M₁' := Function.update M₁ k₀ (delEdgesBetween (M₁ k₀) (pmM.fiber i₀)
      (pmM.support \ pmM.fiber i₀))
    have hM' : ∀ i, 0 < (M₁' i).card := fun i ↦ by
      by_cases h : i = k₀
      · subst h; simp only [M₁', Function.update_self, delEdgesBetween_card]; exact hM i
      · simp only [M₁', Function.update_of_ne h]; exact hM i
    have hParK_del : GraphIso
        (delEdgesBetween (parGraph (M₁ k₀) (N₁ k₀)) (pmParK.fiber i₀)
          (pmParK.support \ pmParK.fiber i₀))
        (parGraph (delEdgesBetween (M₁ k₀) (pmM.fiber i₀) (pmM.support \ pmM.fiber i₀)) (N₁ k₀))
          :=
      par_delEdges_left_iso (M₁ k₀) (N₁ k₀) pmParK pmM i₀
        (fun u hu ↦ by rcases Set.mem_iUnion.mp hu with ⟨_, x, _, hx⟩; exact ⟨x, hx⟩)
        (fun j x ↦ ⟨fun hx ↦ ⟨x, hx, eParK.apply_symm_apply _⟩, fun ⟨x', hx', he⟩ ↦ by
          rw [eParK.apply_symm_apply] at he; cases Sum.inl.inj he; exact hx'⟩)
    have hUpd_iso : GraphIso
        (bigTensGraph (Function.update (fun i ↦ parGraph (M₁ i) (N₁ i)) k₀
          (delEdgesBetween (parGraph (M₁ k₀) (N₁ k₀)) (pmParK.fiber i₀)
            (pmParK.support \ pmParK.fiber i₀))))
        (bigTensGraph (fun i ↦ parGraph (M₁' i) (N₁ i))) :=
      SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr (SimpleGraph.Iso.refl) fun i ↦ by
        by_cases h : i = k₀
        · subst h
          exact (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (Function.update_self i _ _)).trans
            (hParK_del.trans (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by
              simp only [M₁', RelIso.refl_apply, Function.update_self])))
        · exact (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
            (Function.update_of_ne h _ _)).trans
            (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by
              simp only [M₁', RelIso.refl_apply, Function.update_of_ne h]))
    let e1 : GraphIso
        (delEdgesBetween (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁ i)))
          (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
        (contextPlug unitGraph ∅ (bigTensGraph (fun i ↦ parGraph (M₁' i) (N₁ i)))) :=
      ((delEdges_composeChild_iso (⊤ : SimpleGraph (Fin n))
        (fun i ↦ parGraph (M₁ i) (N₁ i)) k₀ pmParK i₀).trans hUpd_iso).trans
        (isoPlugUnitEmpty _)
    have hL_del : GraphIso (delEdgesBetween L (pmL.fiber i₀) (pmL.support \ pmL.fiber i₀))
        (skeletonCompose Qᶜ M₁') :=
      delEdges_compose_subChild_iso Qᶜ M₁ k₀ pmL pmM i₀ hSubK (fun _ _ ↦ Iff.rfl)
    let e2 : GraphIso
        (delEdgesBetween (parGraph L R) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))
        (contextPlug unitGraph ∅ (parGraph (skeletonCompose Qᶜ M₁') R)) :=
      ((par_delEdges_left_iso L R pmY pmL i₀ hLeft (fun _ _ ↦ Iff.rfl)).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr hL_del
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl R))).trans
        (isoPlugUnitEmpty _)
    exact ⟨pmX, .single (.pdrStep unitGraph ∅ Q M₁' N₁ hn hQ hM' e1 e2), by
      simp only [GSplusChain.measure_single]; rfl⟩
  · -- Branch 1b: `pmL.fiber j = V_{σ j}` → eliminate via `pdr_elim_left_zeroMeasure`
    right
    obtain ⟨cElim, hcElim⟩ := pdr_elim_left_zeroMeasure G Q M₁ N₁ hn hM (σ i₀)
    have hSupUniv : pmL.support = Set.univ := by
      ext v; simp only [PrimeModule.support_def, Set.mem_iUnion, Set.mem_univ, iff_true]
      refine ⟨σ.symm (eL v).1, ?_⟩
      rw [hFibEq, Equiv.apply_symm_apply]
      rfl
    let S : Finset (Fin n) := ({σ i₀} : Finset (Fin n))ᶜ
    have hL_del : GraphIso (delEdgesBetween L (pmL.fiber i₀) (pmL.support \ pmL.fiber i₀))
        (parGraph (M₁ (σ i₀))
          (skeletonCompose (compose_subset_graph Qᶜ S)
            (fun a : Fin S.card ↦ M₁ (S.equivFin.symm a).1))) :=
      (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
        (by rw [hFibEq i₀, hSupUniv])).trans (delEdges_compose_single_iso Q M₁ (σ i₀))
    have hY_del : GraphIso
        (parGraph (parGraph (M₁ (σ i₀))
          (skeletonCompose (compose_subset_graph Qᶜ S)
            (fun a : Fin S.card ↦ M₁ (S.equivFin.symm a).1))) R)
        (delEdgesBetween (parGraph L R) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀)) :=
      (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr hL_del.symm
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl R)).trans
        (par_delEdges_left_iso L R pmY pmL i₀ hLeft (fun _ _ ↦ Iff.rfl)).symm
    exact ⟨cElim.isoRight hY_del, by simp [hcElim]⟩

theorem step_pdr_inner_right_single (G : Graph) {n : ℕ} (Q : SimpleGraph (Fin n))
    (M₁ N₁ : Fin n → Graph) (hn : 4 ≤ n) (hQ : Q.IsPrimeGraph) (hM : ∀ i, 0 < (M₁ i).card)
    {M : ℕ} {P : SimpleGraph (Fin M)}
    (pmY : PrimeModule (parGraph (skeletonCompose Qᶜ M₁) (skeletonCompose Q N₁)) M P)
    (i₀ : Fin M)
    (hRight : ∀ u ∈ pmY.support, ∃ b,
      SimpleGraph.FinVertexLabeledGraph.parIso (skeletonCompose Qᶜ M₁) (skeletonCompose Q N₁) u =
        .inr b)
    (pmR : PrimeModule (skeletonCompose Q N₁) M P)
    (hfibR : ∀ k b, b ∈ pmR.fiber k ↔
      (SimpleGraph.FinVertexLabeledGraph.parIso (skeletonCompose Qᶜ M₁) (skeletonCompose Q N₁)).symm
        (.inr b) ∈ pmY.fiber k)
    (hSingle : ∃ k₀ : Fin n,
      pmR.support ⊆ {v | (SimpleGraph.FinVertexLabeledGraph.composeIso Q N₁ v).1 = k₀}) :
    ∃ (pmX : PrimeModule (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁ i))) M P)
      (c : GSplusChain
        (delEdgesBetween (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁ i)))
          (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
        (delEdgesBetween (parGraph (skeletonCompose Qᶜ M₁) (skeletonCompose Q N₁))
          (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))),
      c.measure G = 0 := by
  classical
  obtain ⟨k₀, hSubK⟩ := hSingle
  let L := skeletonCompose Qᶜ M₁
  let R := skeletonCompose Q N₁
  let eR := SimpleGraph.FinVertexLabeledGraph.composeIso Q N₁
  let fibN : Fin M → Set (Fin (N₁ k₀).card) :=
    fun j ↦ {x | eR.symm ⟨k₀, x⟩ ∈ pmR.fiber j}
  let pmN : PrimeModule (N₁ k₀) M P :=
    { hn := pmR.hn, hP := pmR.hP, fiber := fibN
      nonempty := fun j ↦ by
        obtain ⟨v, hv⟩ := pmR.nonempty j
        have hk : (eR v).1 = k₀ := hSubK (Set.mem_iUnion.mpr ⟨j, hv⟩)
        refine ⟨cast (by rw [hk]) (eR v).2, ?_⟩
        change eR.symm ⟨k₀, cast (by rw [hk]) (eR v).2⟩ ∈ pmR.fiber j
        have hsig : (⟨k₀, cast (by rw [hk]) (eR v).2⟩ : (k : Fin n) × Fin (N₁ k).card) = eR v :=
          Sigma.ext hk.symm (cast_heq _ _)
        rw [hsig, eR.symm_apply_apply]; exact hv
      disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun x hi hj ↦
        (pmR.disjoint i j hij).le_bot ⟨hi, hj⟩
      cross_adj := fun i j hij u hu v hv ↦ by
        have := pmR.cross_adj i j hij _ hu _ hv
        rw [← eR.map_adj_iff, eR.apply_symm_apply, eR.apply_symm_apply] at this
        simpa only [SimpleGraph.LabeledGraph.compose_adj, exists_prop, true_and, ne_eq,
          not_true_eq_false, false_and, or_false] using this
      isModule := fun {z} hz {u v} hu hv ↦ by
        rcases Set.mem_iUnion.mp hu with ⟨ku, hku⟩; rcases Set.mem_iUnion.mp hv with ⟨kv, hkv⟩
        have hzout : eR.symm ⟨k₀, z⟩ ∉ pmR.support := fun hm ↦ by
          rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hz (Set.mem_iUnion.mpr ⟨k, hk⟩)
        have hm := pmR.isModule hzout (Set.mem_iUnion.mpr ⟨ku, hku⟩)
          (Set.mem_iUnion.mpr ⟨kv, hkv⟩)
        rw [← eR.map_adj_iff, ← eR.map_adj_iff, eR.apply_symm_apply, eR.apply_symm_apply,
          eR.apply_symm_apply] at hm
        simpa only [SimpleGraph.LabeledGraph.compose_adj, exists_prop, true_and, ne_eq,
          not_true_eq_false, false_and, or_false] using hm }
  let eParK := SimpleGraph.FinVertexLabeledGraph.parIso (M₁ k₀) (N₁ k₀)
  let pmParK : PrimeModule (parGraph (M₁ k₀) (N₁ k₀)) M P :=
    { hn := pmN.hn, hP := pmN.hP
      fiber := fun j ↦ {v | ∃ x ∈ pmN.fiber j, eParK v = .inr x}
      nonempty := fun j ↦ by
        obtain ⟨x, hx⟩ := pmN.nonempty j
        exact ⟨eParK.symm (.inr x), x, hx, eParK.apply_symm_apply _⟩
      disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun v ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩ ↦ by
        rw [h₁] at h₂; cases Sum.inr.inj h₂; exact (pmN.disjoint i j hij).le_bot ⟨hx₁, hx₂⟩
      cross_adj := fun i j hij u ⟨xu, hxu, hu⟩ v ⟨xv, hxv, hv⟩ ↦ by
        rw [← eParK.map_adj_iff, hu, hv, SimpleGraph.LabeledGraph.par_adj_inr]
        exact pmN.cross_adj i j hij xu hxu xv hxv
      isModule := fun {z} hz {u v} hu hv ↦ by
        rcases Set.mem_iUnion.mp hu with ⟨ku, xu, hxu, hzu⟩
        rcases Set.mem_iUnion.mp hv with ⟨kv, xv, hxv, hzv⟩
        rw [← eParK.map_adj_iff, ← eParK.map_adj_iff, hzu, hzv]
        cases hz' : eParK z with
        | inl _ => simp
        | inr xz =>
          rw [SimpleGraph.LabeledGraph.par_adj_inr, SimpleGraph.LabeledGraph.par_adj_inr]
          have hxz : xz ∉ pmN.support := fun hm ↦ by
            rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
            exact hz (Set.mem_iUnion.mpr ⟨k, xz, hk, hz'⟩)
          exact pmN.isModule hxz (Set.mem_iUnion.mpr ⟨ku, hxu⟩)
            (Set.mem_iUnion.mpr ⟨kv, hxv⟩) }
  let pmX := primeModuleComposeChild (⊤ : SimpleGraph (Fin n))
    (fun i ↦ parGraph (M₁ i) (N₁ i)) k₀ pmParK
  let N₁' := Function.update N₁ k₀ (delEdgesBetween (N₁ k₀) (pmN.fiber i₀)
    (pmN.support \ pmN.fiber i₀))
  have hParK_del : GraphIso
      (delEdgesBetween (parGraph (M₁ k₀) (N₁ k₀)) (pmParK.fiber i₀)
        (pmParK.support \ pmParK.fiber i₀))
      (parGraph (M₁ k₀)
        (delEdgesBetween (N₁ k₀) (pmN.fiber i₀) (pmN.support \ pmN.fiber i₀))) :=
    par_delEdges_right_iso (M₁ k₀) (N₁ k₀) pmParK pmN i₀
      (fun u hu ↦ by rcases Set.mem_iUnion.mp hu with ⟨_, x, _, hx⟩; exact ⟨x, hx⟩)
      (fun j x ↦ ⟨fun hx ↦ ⟨x, hx, eParK.apply_symm_apply _⟩, fun ⟨x', hx', he⟩ ↦ by
        rw [eParK.apply_symm_apply] at he; cases Sum.inr.inj he; exact hx'⟩)
  have hUpd_iso : GraphIso
      (bigTensGraph (Function.update (fun i ↦ parGraph (M₁ i) (N₁ i)) k₀
        (delEdgesBetween (parGraph (M₁ k₀) (N₁ k₀)) (pmParK.fiber i₀)
          (pmParK.support \ pmParK.fiber i₀))))
      (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁' i))) :=
    SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr (SimpleGraph.Iso.refl) fun i ↦ by
      by_cases h : i = k₀
      · subst h
        exact (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (Function.update_self i _ _)).trans
          (hParK_del.trans (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by
            simp only [N₁', RelIso.refl_apply, Function.update_self])))
      · exact (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
          (Function.update_of_ne h _ _)).trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by
            simp only [N₁', RelIso.refl_apply, Function.update_of_ne h]))
  let e1 : GraphIso
      (delEdgesBetween (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁ i)))
        (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
      (contextPlug unitGraph ∅ (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁' i)))) :=
    ((delEdges_composeChild_iso (⊤ : SimpleGraph (Fin n))
      (fun i ↦ parGraph (M₁ i) (N₁ i)) k₀ pmParK i₀).trans hUpd_iso).trans
      (isoPlugUnitEmpty _)
  have hR_del : GraphIso (delEdgesBetween R (pmR.fiber i₀) (pmR.support \ pmR.fiber i₀))
      (skeletonCompose Q N₁') :=
    delEdges_compose_subChild_iso Q N₁ k₀ pmR pmN i₀ hSubK (fun _ _ ↦ Iff.rfl)
  let e2 : GraphIso
      (delEdgesBetween (parGraph L R) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))
      (contextPlug unitGraph ∅ (parGraph L (skeletonCompose Q N₁'))) :=
    ((par_delEdges_right_iso L R pmY pmR i₀ hRight hfibR).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl L) hR_del)).trans
      (isoPlugUnitEmpty _)
  exact ⟨pmX, .single (.pdrStep unitGraph ∅ Q M₁ N₁' hn hQ hM e1 e2), by
    simp only [GSplusChain.measure_single]; rfl⟩

end

end Papers.arxiv_2012_01102
